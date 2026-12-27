module

public import RankOutput
public import RankJet
public import RankSchur

@[expose] public section
noncomputable section
namespace PartitionRank.Output
open Classical Finset Matrix Cube MvPolynomial

variable {I J L Y X H Z W F : Type*} [Field F] [Fintype L]

def coefficients (f : (L → F) →ₗ[F] F) (l : L) := f (Pi.single l 1)

theorem linear (f : (L → F) →ₗ[F] F) (v : L → F) : f v = ∑ l, coefficients f l * v l := by
  have e : ∑ l, v l • (Pi.single l 1 : L → F) = v := by ext; simp [Pi.single_apply]
  conv => lhs; rw [← e]
  simp [coefficients,map_sum,mul_comm]

variable [Fintype X] [Fintype Y]

def project (M : Y → I → X → F) (D : Y → L → X → F) : Matrix (Dual M D) L F :=
  Matrix.of fun f => coefficients f.val

theorem projected (M : Y → I → X → F) (D : Y → L → X → F) (y : Y) (v : X → F)
    (f : Dual M D) : applyRow (project M D * Matrix.of (D y)) v f = f.val (applyRow (D y) v) := by
  rw [linear]
  simp only [project,applyRow,Matrix.mul_apply,of_apply,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

omit [Fintype L] [Fintype X] [Fintype Y] in
theorem cols {P : J → X → F} {n : ℕ} (h : Outer P n) (e : W → X) :
    Outer (fun i j => P i (e j)) n := by
  induction h with
  | zero => exact Outer.zero
  | term a b => exact Outer.term a (b ∘ e)
  | add _ _ ih ig => exact ih.add ig
  | mono _ le ih => exact ih.mono le

/-- At a sample, all projected output forms annihilate the old kernel.
Stacking them under the selected rows therefore preserves the rank cap. -/
theorem stack (M : Y → I → X → F) (D : Y → L → X → F) (y : Y) (u : J → I) (v : J → X)
    {n : ℕ} (h : Outer (M y) n) :
    let A := Matrix.of (M y)
    let B := project M D * Matrix.of (D y)
    Outer (fromBlocks (A.submatrix u v) (A.submatrix u id) (B.submatrix id v) B) n := by
  let A := Matrix.of (M y)
  let B := project M D * Matrix.of (D y)
  let N := Sum.elim (fun j => M y (u j)) (fun f => B f)
  have bound : Outer N n := by
    apply kernel h
    intro w hw
    funext q
    cases q with
    | inl j => exact congrFun hw (u j)
    | inr f => exact (projected M D y w f).trans (single M D y w hw f)
  have eq : fromBlocks (A.submatrix u v) (A.submatrix u id) (B.submatrix id v) B =
      Matrix.of (fun i j => N i (Sum.elim v id j)) := by ext (i|i) (j|j) <;> rfl
  change Outer (fromBlocks (A.submatrix u v) (A.submatrix u id) (B.submatrix id v) B) n
  rw [eq]
  exact cols bound _

omit [Fintype X] [Fintype Y] in
theorem clear_project [Fintype J] [DecidableEq J] {R : Type*} [CommRing R]
    (A : Matrix J J R) (B : Matrix J X R) (D : Matrix L X R) (P : Matrix W L R) (v : J → X) :
    Drop.cleared A B ((P*D).submatrix id v) (P*D) =
      P * Drop.cleared A B (D.submatrix id v) D := by
  have e : (P*D).submatrix id v = P * D.submatrix id v := by ext; rfl
  rw [Drop.cleared,Drop.cleared,e,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_assoc,
    Matrix.mul_assoc,Matrix.mul_assoc]

variable [Fintype Z]

omit [Fintype L] [Fintype X] [Fintype Y] in
theorem jet_sum (z : H → Z → F) (s : List H) (a : I → F) (p : I → Poly H Z F)
    (t : Finset I) : jet z s (∑ i ∈ t, C (a i) * p i) = ∑ i ∈ t, a i * jet z s (p i) := by
  induction s generalizing p with
  | nil => simp [jet,map_sum]
  | cons j s ih =>
    simp only [jet,map_sum,pderiv_C_mul,ih,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl; intros
    apply sum_congr rfl; intros; ring

omit [Fintype Y] [Fintype X] in
theorem jet_project (z : H → Z → F) (s : List H) (D : Matrix L X (Poly H Z F))
    (f : (L → F) →ₗ[F] F) (x : X) :
    jet z s (∑ l, C (coefficients f l) * D l x) = f (fun l => jet z s (D l x)) := by
  rw [jet_sum z s _ (fun l => D l x),linear]

end PartitionRank.Output
end
