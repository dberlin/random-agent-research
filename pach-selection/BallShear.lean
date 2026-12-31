module

public import BallCompact

@[expose] public section
noncomputable section
namespace PachSelection.BallSection
open ApexSection MeasureTheory Matrix Finset
open scoped Pointwise
variable {m : ℕ} {v z : Tuple m} {i j : Fin (m+1)}

lemma det_nonzero (hv : 0 < volume.real (simplex v)) : (ballAugment v).det ≠ 0 := by
  intro e
  simp [area,e] at hv

lemma injective (hv : 0 < volume.real (simplex v)) : Function.Injective v := by
  intro a b e
  by_contra ne
  apply det_nonzero hv
  apply det_zero_of_row_eq ne
  funext t
  cases t using Fin.cases with
  | zero => rfl
  | succ t => rw [ballAugment_succ,ballAugment_succ,e]

/-- A simultaneous change of all rows, not a sequence that may depend on
    the current shape. Equality of the two endpoint offsets makes the
    rank-one correction to the identity a determinant-one shear. -/
lemma shear (c : Fin (m+1) → ℝ) (same : c i = c j)
    (move : ∀ t, z t = v t + c t • (v i - v j)) :
    (ballAugment z).det = (ballAugment v).det := by
  let r : Fin (m+1) → ℝ := Pi.single i 1 - Pi.single j 1
  let M := 1 + replicateCol Unit c * replicateRow Unit r
  have price : M.det = 1 := by
    unfold M
    rw [det_one_add_replicateCol_mul_replicateRow]
    simp [r,sub_dotProduct,single_dotProduct,same]
  have h : ballAugment z = M * ballAugment v := by
    unfold M
    rw [add_mul,one_mul,Matrix.mul_assoc]
    ext a b
    rw [Matrix.add_apply,Matrix.mul_apply,Fintype.sum_unique,replicateCol_apply]
    change ballAugment z a b = ballAugment v a b + c a * (r ⬝ᵥ (fun t => ballAugment v t b))
    unfold r
    rw [sub_dotProduct,single_dotProduct,single_dotProduct]
    cases b using Fin.cases with
    | zero => simp
    | succ b =>
      rw [ballAugment_succ,move]
      simp only [PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul,ballAugment_succ,one_mul]
  rw [h,det_mul,price,one_mul]

lemma same_volume (move : ∀ a, z a - v a ∈ ℝ ∙ (v i-v j))
    (edge : z i-v i = z j-v j) (ne : v i ≠ v j) :
    volume.real (simplex z) = volume.real (simplex v) := by
  choose c h using fun a => Submodule.mem_span_singleton.mp (move a)
  have eq : c i = c j := by
    apply smul_left_injective ℝ (sub_ne_zero.mpr ne)
    exact (h i).trans (edge.trans (h j).symm)
  rw [area,area,shear (z:=z) (v:=v) c eq (fun a => by rw [h]; abel)]

end PachSelection.BallSection
