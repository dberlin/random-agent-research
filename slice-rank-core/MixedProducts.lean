module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace SliceCore.Block.Paired
open Classical

variable {X Y I J F : Type} [Field F] {a b m : ℕ}

/-- Two families of products, with the roles of the two axes interchanged. -/
def mixed (A : I → Fin a → X → F) (B : J → Fin a → Y → F)
    (C : I → Fin b → Y → F) (D : J → Fin b → X → F) (i : I) (j : J) (x : X) (y : Y) : F :=
  (∑ k, A i k x * B j k y) + ∑ k, D j k x * C i k y

variable [Fintype X] [Fintype Y] [Fintype J]

private theorem project_products (u : X → F) (v : Y → F)
    (f : Fin a → X → F) (g : Fin a → Y → F) :
    (∑ x, ∑ y, u x * v y * ∑ l, f l x * g l y) =
      ∑ l, (∑ x, u x * f l x) * ∑ y, v y * g l y := by
  simp only [Finset.mul_sum]
  conv_lhs =>
    enter [2, x]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Projecting against `m` simple tensors factors through one coordinate per
probe and per summand, regardless of which axis carries the row index. -/
theorem mixed_rank (A : I → Fin a → X → F) (B : J → Fin a → Y → F)
    (C : I → Fin b → Y → F) (D : J → Fin b → X → F)
    (u : Fin m → X → F) (v : Fin m → Y → F) :
    (Matrix.of fun i j => ∑ k, ∑ x, ∑ y, u k x * v k y * mixed A B C D i j x y).rank ≤
      (a+b)*m := by
  let L : Matrix I (Fin m × (Fin a ⊕ Fin b)) F := Matrix.of fun i t =>
    Sum.elim (fun l => ∑ x, u t.1 x * A i l x) (fun l => ∑ y, v t.1 y * C i l y) t.2
  let R : Matrix (Fin m × (Fin a ⊕ Fin b)) J F := Matrix.of fun t j =>
    Sum.elim (fun l => ∑ y, v t.1 y * B j l y) (fun l => ∑ x, u t.1 x * D j l x) t.2
  have factor : (Matrix.of fun i j => ∑ k, ∑ x, ∑ y,
      u k x * v k y * mixed A B C D i j x y) = L * R := by
    ext i j
    rw [Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro k _
    simp only [mixed, mul_add, Finset.sum_add_distrib, project_products, Fintype.sum_sum_type,
      L, R, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
  rw [factor]
  apply (Matrix.rank_mul_le_left L R).trans
  apply L.rank_le_card_width.trans
  simp [Nat.mul_comm]

#check mixed
#check mixed_rank
#print axioms mixed_rank
end SliceCore.Block.Paired
