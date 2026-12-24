module

public import GenericGrid

@[expose] public section
noncomputable section
namespace SliceCore.Block.TensorBasis

abbrev Params (m n p : ℕ) := (Fin m × Fin m) ⊕ (Fin n × Fin n) ⊕ (Fin p × Fin p)
abbrev Grid (m n p : ℕ) := Fin m × Fin n × Fin p

variable {F : Type} [Field F] {m n p : ℕ} (x : Params m n p → F)

def matrix : Matrix (Grid m n p) (Grid m n p) F := Matrix.of fun i j =>
  x (.inl (i.1, j.1)) * x (.inr (.inl (i.2.1, j.2.1))) * x (.inr (.inr (i.2.2, j.2.2)))

def change : (Grid m n p → F) →ₗ[F] (Grid m n p → F) := (matrix x).mulVecLin

theorem change_apply (T : Grid m n p → F) (i : Grid m n p) :
    change x T i = ∑ j : Grid m n p, x (.inl (i.1, j.1)) * x (.inr (.inl (i.2.1, j.2.1))) *
      x (.inr (.inr (i.2.2, j.2.2))) * T j := rfl

def delta : Params m n p → F
  | .inl (a, b) => if a = b then 1 else 0
  | .inr (.inl (a, b)) => if a = b then 1 else 0
  | .inr (.inr (a, b)) => if a = b then 1 else 0

theorem matrix_delta : matrix (delta (F := F) (m := m) (n := n) (p := p)) = 1 := by
  ext ⟨a, b, c⟩ ⟨d, e, f⟩
  simp [matrix, delta, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

theorem change_delta (T : Grid m n p → F) : change delta T = T := by
  unfold change
  rw [matrix_delta, Matrix.mulVecLin_apply, Matrix.one_mulVec]

theorem change_injective (h : ∀ y : Params m n p → F, (matrix y).rank ≤ (matrix x).rank) :
    Function.Injective (change x) := by
  have hd := h delta
  rw [matrix_delta, Matrix.rank_one] at hd
  apply LinearMap.injective_iff_surjective.mpr
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_pi]
  exact le_antisymm (Matrix.rank_le_card_width (matrix x)) hd

theorem change_mem (B : Subfield F) (hx : ∀ a, x a ∈ B) (T : Grid m n p → F)
    (hT : ∀ j, T j ∈ B) (i : Grid m n p) : change x T i ∈ B := by
  rw [change_apply]
  exact B.sum_mem fun j _ => B.mul_mem (B.mul_mem (B.mul_mem (hx _) (hx _)) (hx _)) (hT j)

def changeXY (A : Fin m × Fin n → F) (i : Fin m × Fin n) : F :=
  ∑ j : Fin m × Fin n, x (.inl (i.1, j.1)) * x (.inr (.inl (i.2, j.2))) * A j

def changeZ (v : Fin p → F) (i : Fin p) : F := ∑ j, x (.inr (.inr (i, j))) * v j

def changeX (v : Fin m → F) (i : Fin m) : F := ∑ j, x (.inl (i, j)) * v j

def changeYZ (A : Fin n × Fin p → F) (i : Fin n × Fin p) : F :=
  ∑ j : Fin n × Fin p, x (.inr (.inl (i.1, j.1))) * x (.inr (.inr (i.2, j.2))) * A j

theorem change_xy_z (A : Fin m × Fin n → F) (v : Fin p → F) :
    change x (fun i => A (i.1, i.2.1) * v i.2.2) =
      fun i => changeXY x A (i.1, i.2.1) * changeZ x v i.2.2 := by
  funext i
  simp only [change_apply, changeXY, changeZ, Grid, Fintype.sum_prod_type, Finset.sum_mul]
  simp only [Finset.mul_sum]
  simp only [mul_assoc, mul_left_comm, mul_comm]

theorem change_x_yz (v : Fin m → F) (A : Fin n × Fin p → F) :
    change x (fun i => v i.1 * A i.2) = fun i => changeX x v i.1 * changeYZ x A i.2 := by
  funext i
  simp only [change_apply, changeX, changeYZ, Grid, Fintype.sum_prod_type, Finset.sum_mul]
  simp only [Finset.mul_sum]
  simp only [mul_assoc, mul_left_comm, mul_comm]

#check change_apply
#print axioms change_apply
#check matrix_delta
#print axioms matrix_delta
#check change_delta
#print axioms change_delta
#check change_injective
#print axioms change_injective
#check change_mem
#print axioms change_mem
#check change_xy_z
#print axioms change_xy_z
#check change_x_yz
#print axioms change_x_yz
end SliceCore.Block.TensorBasis
