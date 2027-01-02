module

public import ExteriorCertified
public import ExteriorCostUpper
import all ExteriorFieldCost

noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.FieldCost
open C16 Diagonal Real Set ConeTransfer

variable {s : Strip} {n : ℕ} {K x : ℝ}

/-- The opposite sign of the paired root test pays for both truncation errors
before division by the positive ray mass. -/
public theorem correction_upper (hs : s.Covers n K) (hx : x ∈ SignedTangent.band n) (hx₀ : 0 < x)
    (he : SignedTangent.H n x = K*SignedTangent.L n x) (hu : Upper s (1/n) x) :
    (n:ℝ)*diagonalCorrection n K (reference n K x) x (value (degree s) (C16.H s n K)) ≤ 0.4 := by
  have hz : reference n K x ∈ Icc (0:ℝ) 1 :=
    Ioo_subset_Icc_self ((Roots.result hs hx hx₀ he).ref (ε := bias)
      (by norm_num [bias_exact,Slope.nano]) (by norm_num [bias_exact,Slope.nano])).mem
  have hx' := abscissa_le hs hx he
  have ha := accurate hs.1 hx hx₀.le hx'
  have h := hu _ _ _ _ (cell hs hx hx₀ he)
  obtain ⟨hr,hT⟩ := recover hs hx hx₀ he
  rw [target,hr,hT] at h
  have herr := numerator_error hs hx hx₀.le hx' ha hz
  rw [numerator_exact hs hx (balance hs hx hx₀ he hz)] at herr
  have hm := ha 0 0 (by decide) le_rfl
  rw [base] at hm
  apply le_of_mul_le_mul_left _ (mass_pos_ray (by linarith [hs.1]) hx)
  linarith only [h,(abs_le.mp herr).2,(abs_le.mp hm).1]

end SphericalCovering.AngularLoss.Exterior.FieldCost

namespace SphericalCovering.AngularLoss.Exterior.C16.Cone
open Real Set Slope FieldCost

variable {s : Strip} {n : ℕ} {K t : ℝ}

/-- The unshifted first residual controls the price minus the unshifted
correction. Neither a shift bound nor the other two residuals are needed. -/
public theorem root_price_upper (hs : s.Covers n K) (ht : t ∈ SignedTangent.band n) (ht₀ : 0 < t)
    (he : SignedTangent.H n t = K*SignedTangent.L n t) (h : C16.Bounds s n K)
    (hu : Upper s (1/n) t) : tangentValue n (centerPrice s n K) t ≤ 1.01 := by
  let z := reference n K t
  have hz : z ∈ Icc (0:ℝ) 1 :=
    Ioo_subset_Icc_self ((Roots.result hs ht ht₀ he).ref (ε := bias)
      (by norm_num [bias_exact,nano]) (by norm_num [bias_exact,nano])).mem
  have hm : 0.38 ≤ angularM n t := by
    have h₀ := (Axis.mass hs).mass.val z hz
    rw [M,axis_reference hs] at h₀
    exact le_trans (by cases s <;> norm_num [row]) h₀
  have hg : guide s bias z ≤ 1.000002 := by
    have hζ : (row s).ζ ∈ Icc (0:ℝ) 1 := by cases s <;> norm_num [row]
    have hd : (z-(row s).ζ)^2 ≤ 1 := by nlinarith [hz.1,hz.2,hζ.1,hζ.2]
    have hγ : (bias:ℝ) ≤ 0.000002 := by norm_num [bias_exact]
    unfold guide
    linarith only [mul_le_mul hγ hd (sq_nonneg _) (by norm_num)]
  have he₁ := (abs_le.mp (h.first.val z hz)).2
  rw [Diagonal.first,← Diagonal.first_exact (by linarith [hs.1]) (zero_lt_one.trans hs.2.1)
    (axis_band hs hz).2,Kernel.F,axis_reference hs] at he₁
  have hr : (row s).n₁*pico ≤ 0.000000001 := by cases s <;> norm_num [row,pico]
  have hf : tangentValue n (centerPrice s n K) t -
      diagonalCorrection n K z t (Diagonal.value (degree s) (C16.H s n K)) ≤ 1.0001 := by
    apply le_of_mul_le_mul_left _ (show 0 < angularM n t by linarith only [hm])
    linarith only [he₁,hr,hm,mul_le_mul_of_nonneg_left hg (show 0 ≤ angularM n t by linarith only [hm])]
  have hd : diagonalCorrection n K z t (Diagonal.value (degree s) (C16.H s n K)) ≤ 0.0099 := by
    apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) by linarith [hs.1])
    linarith only [correction_upper hs ht ht₀ he hu,hs.1]
  linarith only [hf,hd]

end SphericalCovering.AngularLoss.Exterior.C16.Cone
