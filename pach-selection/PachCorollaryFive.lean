module

public import PachSymmetryFactor
public import PachUpper

@[expose] public section
noncomputable section
namespace PachSelection
open Real Finset
variable {d : ℕ}

/-- The tree bound dominates the separated-sphere bound, even before
using any estimate for the symmetry fraction. -/
lemma angle_upper_comparison (hd : 0 < d) :
    √((d:ℝ)+1) / ((d.factorial:ℝ)*ballKappa d) * ((d:ℝ)/(d+1))^((d:ℝ)/2) ≤
      2^d/(symmetryFactor d*d.factorial*ballKappa d) := by
  have hk := ballKappa_pos hd
  have hp := symmetryFactor_pos d
  have h₁ : ((d:ℝ)/(d+1))^((d:ℝ)/2) ≤ 1 := by
    apply rpow_le_one (by positivity) _ (by positivity)
    rw [div_le_one (by positivity)]
    linarith
  have h₂ : √((d:ℝ)+1) ≤ (2:ℝ)^d := by
    have h : (d:ℝ)+1 ≤ 2^d := by exact_mod_cast (show d+1 ≤ 2^d from d.lt_two_pow_self)
    refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
    exact h.trans (le_self_pow₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) (by norm_num))
  refine le_trans (mul_le_of_le_one_right (by positivity) h₁) ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc (symmetryFactor d),
    ← mul_assoc _ (symmetryFactor d)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact le_trans (mul_le_of_le_one_right (by positivity) (symmetryFactor_le_one d)) h₂

/-- Corollary 5, in fact for an arbitrary common translation of the
vertex cones. At `p=0` the normalized volumes are the solid angles. -/
theorem corollary5 (hd : 0 < d) (x : Fin (d+1) → PachPoint d)
    (hx : (ballAugment x).det ≠ 0) (p : PachPoint d) :
    (∏ i, ballConeVolume x i p / ballKappa d) ^ (↑(d+1 : ℕ) : ℝ)⁻¹ ≤
      2^d/(symmetryFactor d*d.factorial*ballKappa d) :=
  (ballConeVolume_geom_mean_le hd x p hx).trans (angle_upper_comparison hd)

lemma corollary5_min (hd : 0 < d) (x : Fin (d+1) → PachPoint d)
    (hx : (ballAugment x).det ≠ 0) :
    ∃ i, ballConeVolume x i 0 / ballKappa d ≤ 2^d/(symmetryFactor d*d.factorial*ballKappa d) := by
  obtain ⟨i,_,hi⟩ := exists_min_image univ (fun j => ballConeVolume x j 0 / ballKappa d) univ_nonempty
  exact ⟨i,(le_of_ballConeVolume hd x 0 hx (fun j => hi j (mem_univ _))).trans
    (angle_upper_comparison hd)⟩

end PachSelection
