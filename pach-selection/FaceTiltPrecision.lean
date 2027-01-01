module

public import FaceLayerGram
public import PlackettPublic

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Flux
open Matrix Finset Real
variable {κ : Type} [Fintype κ] {A : Matrix κ κ ℝ}

/-- The negative part of a solution has nonpositive energy if the right
hand side is nonnegative. This gives the M-matrix inverse property without
the need to evaluate a Neumann series. -/
lemma solution_nonneg (ha : A.PosDef) (hn : ∀ i j, i ≠ j → A i j ≤ 0)
    {x : κ → ℝ} (hx : ∀ i, 0 ≤ (A *ᵥ x) i) (k : κ) : 0 ≤ x k := by
  let y := fun i => min (x i) 0
  let z := fun i => max (x i) 0
  have h : x = y+z := by funext i; simp [y,z,min_add_max]
  have hy (i) : y i ≤ 0 := min_le_right _ _
  have hz (i) : 0 ≤ z i := le_max_right _ _
  have hxy : y ⬝ᵥ A *ᵥ x ≤ 0 := sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg (hy i) (hx i)
  have hyz : 0 ≤ y ⬝ᵥ A *ᵥ z := by
    simp only [Matrix.mulVec,dotProduct,mul_sum]
    refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
    by_cases hij : i = j
    · subst j
      rcases le_total (x i) 0 with hi|hi
      · simp [z,max_eq_right hi]
      simp [y,min_eq_right hi]
    exact mul_nonneg_of_nonpos_of_nonpos (hy i) (mul_nonpos_of_nonpos_of_nonneg (hn i j hij) (hz j))
  have he : y = 0 := by
    by_contra hne
    have hp := ha.dotProduct_mulVec_pos hne
    rw [star_trivial] at hp
    rw [h,mulVec_add,dotProduct_add] at hxy
    exact (add_pos_of_pos_of_nonneg hp hyz).not_ge hxy
  rw [h,he,zero_add]; exact hz k

variable [DecidableEq κ]

lemma precision_nonneg (ha : A.PosDef) (hn : ∀ i j, i ≠ j → A i j ≤ 0) (i j : κ) :
    0 ≤ A⁻¹ i j := by
  have ht : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha.det_pos.ne')
  refine solution_nonneg ha hn (x := fun k => A⁻¹ k j) (fun k => ?_) i
  change 0 ≤ (A * A⁻¹) k j
  rw [ht,Matrix.one_apply]; split <;> norm_num

lemma precision_diagonal (ha : A.PosDef) (hn : ∀ i j, i ≠ j → A i j ≤ 0)
    (hd : ∀ i, A i i = 1) (i : κ) : 1 ≤ A⁻¹ i i := by
  have ht : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha.det_pos.ne')
  have hh : (∑ j, A i j*A⁻¹ j i) = 1 := by change (A*A⁻¹) i i = 1; rw [ht,Matrix.one_apply_eq]
  rw [← hh]
  refine le_trans (sum_le_sum (g := fun j => if i = j then A⁻¹ i i else 0) (fun j _ => ?_)) (by simp)
  split
  next h => subst j; rw [hd,one_mul]
  next h => exact mul_nonpos_of_nonpos_of_nonneg (hn i j h) (precision_nonneg ha hn j i)

end PachSelection.Orthant.Flux
