module

public import Proxy
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.Fintype.Pi

@[expose] public section
noncomputable section
namespace SliceCore.Block
open Classical
variable {I V F : Type} [Field F] {t : ℕ}

abbrev Table (I V F : Type) := (I → V) → F

/-- A table depending only on the named axes, represented on the whole grid. -/
def On (D : Finset I) (u : Table I V F) : Prop :=
  ∀ x y, (∀ i ∈ D, x i = y i) → u x = u y

def Fits (S : I → Finset V) (D : Finset I) (u : Table I V F) : Prop :=
  ∀ x, u x ≠ 0 → ∀ i ∈ D, x i ∈ S i

/-- The free multiplier of generator j uses D j, not its complement. -/
structure System (A : Finset I) (V F : Type) [Field F] (t : ℕ) where
  D : Fin t → Finset I
  sub : ∀ j, D j ⊆ A
  g : Fin t → Table I V F
  depends : ∀ j, On (A \ D j) (g j)

variable {A : Finset I}

def System.space (G : System A V F t) : Submodule F (Table I V F) where
  carrier := {T | ∃ u : Fin t → Table I V F, (∀ j, On (G.D j) (u j)) ∧ T = ∑ j, G.g j * u j}
  zero_mem' := ⟨fun _ => 0, fun _ _ _ _ => rfl, by simp⟩
  add_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    refine ⟨fun j => u j + v j, fun j x y h => congrArg₂ (· + ·) (hu j x y h) (hv j x y h), ?_⟩
    simp only [mul_add, Finset.sum_add_distrib]
  smul_mem' := by
    rintro c _ ⟨u, hu, rfl⟩
    refine ⟨fun j => c • u j, fun j x y h => congrArg (c • ·) (hu j x y h), ?_⟩
    simp only [Finset.smul_sum, mul_smul_comm]

theorem System.mem (G : System A V F t) (T : Table I V F) :
    T ∈ G.space ↔ ∃ u : Fin t → Table I V F, (∀ j, On (G.D j) (u j)) ∧ T = ∑ j, G.g j * u j := Iff.rfl

/-- One mode-wise linear operation for each subproduct, compatible on disjoint factors. -/
structure Sketch (A : Finset I) (V F : Type) [Field F] where
  act : Finset I → Table I V F →ₗ[F] Table I V F
  localize : ∀ {D}, D ⊆ A → ∀ {u}, On D u → On D (act D u)
  split : ∀ {D}, D ⊆ A → ∀ {f g}, On (A \ D) f → On D g →
    act A (f * g) = act (A \ D) f * act D g

def Sketch.image (P : Sketch A V F) (G : System A V F t) : System A V F t where
  D := G.D
  sub := G.sub
  g j := P.act (A \ G.D j) (G.g j)
  depends j := P.localize Finset.sdiff_subset (G.depends j)

theorem Sketch.map_mem (P : Sketch A V F) (G : System A V F t) {T : Table I V F}
    (h : T ∈ G.space) : P.act A T ∈ (P.image G).space := by
  obtain ⟨u, hu, rfl⟩ := (G.mem _).mp h
  refine ((P.image G).mem _).mpr ⟨fun j => P.act (G.D j) (u j),
    fun j => P.localize (G.sub j) (hu j), ?_⟩
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => P.split (G.sub j) (G.depends j) (hu j)

def Sketch.Small (P : Sketch A V F) (S : I → Finset V) : Prop :=
  ∀ {D}, D ⊆ A → ∀ {u}, On D u → Fits S D (P.act D u)

/-- A bounded-width simultaneous separator for an arbitrary finite list of failures. -/
def Separates (A : Finset I) (V F : Type) [Field F] (t b : ℕ) : Prop :=
  ∀ {J : Type} [Fintype J] (G : J → System A V F t) (T : J → Table I V F),
    (∀ j, On A (T j)) → (∀ j, T j ∉ (G j).space) →
    ∃ (P : Sketch A V F) (S : I → Finset V), (∀ i ∈ A, (S i).card ≤ b) ∧ P.Small S ∧
      ∀ j, P.act A (T j) ∉ (P.image (G j)).space

#print axioms Sketch.map_mem
end SliceCore.Block
