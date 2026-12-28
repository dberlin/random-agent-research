module

public import ApexSectionReduction
import all ApexProductOne

@[expose] public section
noncomputable section
namespace PachSelection.ApexSection
open MeasureTheory Real Finset ApexGap ConeRow

private theorem line_regular (x : ApexSlope.Vertices 1) (hx : (ballAugment x).det ≠ 0) : ApexRegular x := by
  have h : 0 < ‖x 1 - x 0‖ := by
    have t := abs_pos.mpr hx
    rw [abs_det_interval x 0] at t
    exact t
  refine ⟨_,h,?_⟩
  intro i j ne
  fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | rfl | exact norm_sub_rev _ _

/-- Theorem 10 for every positive dimension, with no comparison hypothesis
for intervals and no marginal hypothesis in the one-dimensional apex case. -/
theorem apexProduct {k : ℕ} (hk : 0 < k) (pl : 2 ≤ k → PrekopaLeindler k)
    (ft : 3 ≤ k → FejesToth (k-1)) (x : ApexSlope.Vertices k) (p : V k) (hx : (ballAugment x).det ≠ 0) :
    (∏ i, ballConeVolume x i p) ^ (↑(k+1 : ℕ) : ℝ)⁻¹ ≤ ballKappa k * regularSolidAngle k ∧
      ((∏ i, ballConeVolume x i p) ^ (↑(k+1 : ℕ) : ℝ)⁻¹ = ballKappa k * regularSolidAngle k ↔
        p = 0 ∧ ApexRegular x) := by
  cases k with
  | zero => omega
  | succ m =>
    rcases m.eq_zero_or_pos with rfl|hm
    · have hr := line_regular x hx
      have h := apexProduct_regular (by decide : 0 < 1) hr
      have e : ballKappa 1 * regularSolidAngle 1 = ballKappa 1 * (1/2) := by
        rw [← h]
        simpa only [Nat.cast_add,Nat.cast_one,one_div,show (1:ℝ)+1 = 2 by norm_num] using
          (apexProduct_one x 0 hx).2.mpr rfl
      rw [e,and_iff_left hr]
      simpa only [Nat.cast_add,Nat.cast_zero,Nat.cast_one,zero_add,one_div,
        show (1:ℝ)+1 = 2 by norm_num] using apexProduct_one x p hx
    · exact apex hm (pl (by omega)) (fun h => ft (by omega)) x p hx

#check apexProduct
#print axioms apexProduct

end PachSelection.ApexSection
