module

public import DenseHCGraph
public import DenseHCCircuit
public import Mathlib.Data.Fintype.Sum

@[expose] public section

namespace DenseHC

variable {A V S B : Type}

/-- A proposition depending on at most one bit, with constants allowed. -/
def LocalBit (p : (A → Bool) → Prop) : Prop :=
  (∀ x, p x ↔ p (fun _ => false)) ∨ ∃ a : A, ∃ u : Bool → Prop, ∀ x, p x ↔ u (x a)

theorem local_const (P : Prop) : LocalBit (A := A) (fun _ => P) := Or.inl fun _ => Iff.rfl

theorem LocalBit.withFixed {p : (A → Bool) → Prop} (h : LocalBit p) (P : Prop) :
    LocalBit (fun x => p x ∧ P) := by
  rcases h with h|⟨a,u,h⟩
  · exact Or.inl (fun x => and_congr_left' (h x))
  · exact Or.inr ⟨a,fun b => u b ∧ P,fun x => and_congr_left' (h x)⟩

/-- A permutation of positions takes the observed row/column to the reference
    row/column and fixes every position which is a constant one. -/
def Stable (r : (A → Bool) → V → Prop) : Prop :=
  ∀ x, ∃ e : V ≃ V, (∀ j, r x j ↔ r (fun _ => false) (e j)) ∧
    ∀ j, (∀ y, r y j) → e j = j

theorem stable_const (r : V → Prop) : Stable (A := A) (fun _ => r) :=
  fun _ => ⟨Equiv.refl _,fun _ => Iff.rfl,fun _ _ => rfl⟩

theorem Stable.sum {r : (A → Bool) → S → Prop} {t : (A → Bool) → B → Prop}
    (hr : Stable r) (ht : Stable t) : Stable (fun x => Sum.elim (r x) (t x)) := by
  intro x
  obtain ⟨e,he,fe⟩ := hr x
  obtain ⟨f,hf,ff⟩ := ht x
  refine ⟨Equiv.sumCongr e f, ?_, ?_⟩
  · rintro (i|j)
    · exact he i
    · exact hf j
  · rintro (i|j) h
    · exact congrArg Sum.inl (fe i h)
    · exact congrArg Sum.inr (ff j h)

theorem Stable.card {r : (A → Bool) → V → Prop} (hr : Stable r) (x : A → Bool) :
    Nat.card {i // r x i} = Nat.card {i // r (fun _ => false) i} := by
  obtain ⟨e,he,_⟩ := hr x
  exact Nat.card_congr (Equiv.subtypeEquiv e he)

structure Uniform (G : (A → Bool) → DGraph V) : Prop where
  simple : ∀ x i, ¬G x i i
  literal : ∀ i j, LocalBit (fun x => G x i j)
  row : ∀ i, Stable (fun x j => G x i j)
  col : ∀ j, Stable (fun x i => G x i j)

variable {G : (A → Bool) → DGraph V}

theorem Uniform.fixed [Fintype V] (hg : Uniform G) (x : A → Bool) :
    SameDegrees (G x) (G (fun _ => false)) :=
  fun i => ⟨(hg.row i).card x,(hg.col i).card x⟩

noncomputable def matrix (G : (A → Bool) → DGraph V) (x : A → Bool) (ij : V × V) : Bool := by
  classical
  exact decide (G x ij.1 ij.2)

theorem Uniform.signed [Nonempty A] (hg : Uniform G) : Signed (matrix G) := by
  classical
  rintro ⟨i,j⟩
  rcases hg.literal i j with h | ⟨a,u,h⟩
  · obtain ⟨a⟩ := ‹Nonempty A›
    exact ⟨a,fun _ => matrix G (fun _ => false) (i,j),fun x => by simp [matrix,h x]⟩
  · exact ⟨a,fun b => decide (u b),fun x => by simp [matrix,h x]⟩

end DenseHC
