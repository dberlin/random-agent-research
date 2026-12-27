module

public import PartitionRank
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace PartitionRank
open Classical GraphWitness

variable {X Y F : Type*} [Field F]

/-- An outer-product presentation. The two index types need not coincide. -/
inductive Outer : (X → Y → F) → ℕ → Prop where
  | zero : Outer 0 0
  | term (u : X → F) (v : Y → F) : Outer (fun x y => u x * v y) 1
  | add {A B : X → Y → F} {m n : ℕ} : Outer A m → Outer B n → Outer (A+B) (m+n)
  | mono {A : X → Y → F} {m n : ℕ} : Outer A m → m ≤ n → Outer A n

namespace Outer
variable {M : X → Y → F} {n : ℕ}

theorem zero_of_cost_zero (h : Outer M n) (hn : n = 0) : M = 0 := by
  induction h with
  | zero => rfl
  | term => contradiction
  | add _ _ ih ig => rw [ih (by omega), ig (by omega), zero_add]
  | mono _ _ ih => exact ih (by omega)

theorem columnOp (h : Outer M n) (b : Y) (v : Y → F) :
    Outer (fun x y => M x y - M x b * v y) n := by
  induction h with
  | zero => simp; exact Outer.zero
  | term f g =>
    simpa only [mul_sub, mul_assoc] using Outer.term f (fun y => g y - g b * v y)
  | add _ _ ih ig =>
    convert ih.add ig using 1
    funext x y
    simp only [Pi.add_apply]
    ring
  | mono _ le ih => exact ih.mono le

theorem rowOp (h : Outer M n) (a : X) (u : X → F) :
    Outer (fun x y => M x y - u x * M a y) n := by
  induction h with
  | zero => simp; exact Outer.zero
  | term f g =>
    simpa only [sub_mul, mul_assoc] using Outer.term (fun x => f x - u x * f a) g
  | add _ _ ih ig =>
    convert ih.add ig using 1
    funext x y
    simp only [Pi.add_apply]
    ring
  | mono _ le ih => exact ih.mono le

private theorem eliminateRow (h : Outer M n) (a : X) (b : Y) (hne : M a b ≠ 0) :
    ∃ u : X → F, Outer (fun x y => M x y - u x * M a y) (n-1) := by
  induction h with
  | zero => exact (hne rfl).elim
  | term f g =>
    have hf := left_ne_zero_of_mul hne
    refine ⟨fun x => f x / f a, ?_⟩
    convert (Outer.zero (X := X) (Y := Y) (F := F)) using 1
    funext x y
    simp only [Pi.zero_apply]
    field_simp
    ring
  | @add A B m k ha hb ih ig =>
    by_cases hA : A a b = 0
    · have hB : B a b ≠ 0 := by simpa [hA] using hne
      obtain ⟨u,hu⟩ := ig hB
      have hk : k ≠ 0 := fun e => hB (by rw [hb.zero_of_cost_zero e]; rfl)
      refine ⟨u, ?_⟩
      convert ((ha.rowOp a u).add hu).mono (show m + (k-1) ≤ m+k-1 by omega) using 1
      funext x y
      simp only [Pi.add_apply]
      ring
    · obtain ⟨u,hu⟩ := ih hA
      have hm : m ≠ 0 := fun e => hA (by rw [ha.zero_of_cost_zero e]; rfl)
      refine ⟨u, ?_⟩
      convert (hu.add (hb.rowOp a u)).mono (show m-1+k ≤ m+k-1 by omega) using 1
      funext x y
      simp only [Pi.add_apply]
      ring
  | mono _ le ih =>
    obtain ⟨u,hu⟩ := ih hne
    exact ⟨u, hu.mono (Nat.sub_le_sub_right le 1)⟩

/-- The pivot used in the residual need not occur in the presentation. -/
theorem pivot (h : Outer M n) (a : X) (b : Y) (hne : M a b ≠ 0) :
    Outer (fun x y => M x y - M x b * (M a y / M a b)) (n-1) := by
  obtain ⟨u,hu⟩ := h.eliminateRow a b hne
  convert hu.columnOp b (fun y => M a y / M a b) using 1
  funext x y
  field_simp
  ring

end Outer

/-- Rank bound tested on a rectangle; factors are arbitrary off the rectangle. -/
def Rectangle (M : X → Y → F) (A : Set X) (B : Set Y) (n : ℕ) : Prop :=
  ∃ N, Outer N n ∧ ∀ x ∈ A, ∀ y ∈ B, N x y = M x y

/-- Disjoint matrix completion, with partial sides. At each step adjoining a
pivot to a disjoint test box is legal after deleting the two crossed labels.
These are restored as one row and one column, not as a second pivot. -/
theorem matrixCompletion (M : X → X → F) (A B : Set X) (n : ℕ)
    (h : ∀ U ⊆ A, ∀ V ⊆ B, Disjoint U V → Rectangle M U V n) :
    ∃ N, Outer N (3*n) ∧ ∀ x ∈ A, ∀ y ∈ B, x ≠ y → N x y = M x y := by
  induction n generalizing M A B with
  | zero =>
    refine ⟨0,Outer.zero,?_⟩
    intro x hx y hy hxy
    obtain ⟨N,hN,e⟩ := h {x} (Set.singleton_subset_iff.mpr hx)
      {y} (Set.singleton_subset_iff.mpr hy) (Set.disjoint_singleton.mpr hxy)
    rw [← e x rfl y rfl, hN.zero_of_cost_zero rfl]
  | succ n ih =>
    by_cases hz : ∀ x ∈ A, ∀ y ∈ B, x ≠ y → M x y = 0
    · exact ⟨0,Outer.zero.mono (Nat.zero_le _),fun x hx y hy hxy => (hz x hx y hy hxy).symm⟩
    push Not at hz
    obtain ⟨a,ha,b,hb,hab,hn⟩ := hz
    let P (x y : X) := M x b * (M a y / M a b)
    let D := M - P
    have small : ∀ U ⊆ A \ {b}, ∀ V ⊆ B \ {a}, Disjoint U V → Rectangle D U V n := by
      intro U hU V hV hd
      have hu : insert a U ⊆ A := Set.insert_subset ha fun _ hx => (hU hx).1
      have hv : insert b V ⊆ B := Set.insert_subset hb fun _ hy => (hV hy).1
      have dis : Disjoint (insert a U) (insert b V) := by
        apply Set.disjoint_left.mpr
        intro x hx hy
        rcases hx with rfl | hx <;> rcases hy with hy | hy
        · exact hab hy
        · exact (hV hy).2 rfl
        · exact (hU hx).2 hy
        · exact Set.disjoint_left.mp hd hx hy
      obtain ⟨W,hw,eq⟩ := h _ hu _ hv dis
      have e := eq a (Or.inl rfl) b (Or.inl rfl)
      refine ⟨_, hw.pivot a b (by rwa [e]), ?_⟩
      intro x hx y hy
      rw [eq x (Or.inr hx) y (Or.inr hy), eq x (Or.inr hx) b (Or.inl rfl),
        eq a (Or.inl rfl) y (Or.inr hy), e]
      rfl
    obtain ⟨N,hN,eq⟩ := ih D _ _ small
    let C := N + P
    let row (x : X) : F := if x = b then 1 else 0
    let col (y : X) : F := if y = a then 1 else 0
    let R (y : X) := M b y - C b y
    let S (x : X) := if x = b then 0 else M x a - C x a
    have hc : Outer C (3*n+1) := hN.add (Outer.term (fun x => M x b) (fun y => M a y / M a b))
    refine ⟨_, ((hc.add (Outer.term row R)).add (Outer.term S col)).mono (by omega), ?_⟩
    intro x hx y hy hxy
    simp only [Pi.add_apply]
    by_cases xb : x = b
    · subst x
      simp [row, S, R]
    by_cases ya : y = a
    · subst y
      simp [row, S, col, xb]
    have e := eq x ⟨hx,xb⟩ y ⟨hy,ya⟩ hxy
    simp [C, row, col, xb, ya, e, D]

end PartitionRank
end
