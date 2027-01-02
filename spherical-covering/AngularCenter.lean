module

public import AngularTangents

@[expose] public section

noncomputable section
namespace SphericalCovering.AngularLoss
open Real Module SignedTangent Finset

variable {n : ℕ} {K c t : ℝ} {R : Band}

/-- Quantities at the common root of the regular and actual ray tests. -/
def centerM (n : ℕ) (t : ℝ) := (1 - 1/(n:ℝ)) * angularM n t
def centerQ (n : ℕ) (t : ℝ) := 1 - (1 - 1/(n:ℝ)) * t * angularM n t
def centerB (n : ℕ) (t : ℝ) := 1 - (1 - 1/(n:ℝ)) * angularN n t * (t + angularM n t)
def centerD (n : ℕ) (K t : ℝ) := centerQ n t - K * centerB n t

/-- Polynomial tests in the unscaled center variables. The factor `γ`
is any certified positive lower bound on the normalized price at the root. -/
structure CenterSigns (n : ℕ) (K c t : ℝ) (R : Band) where
  γ : ℝ
  positive : 0 < γ
  lower : γ ≤ tangentValue n c t
  root : (93/100)^2 * K * centerM n t ^ 2 ≤ 1
  beta : K * (55/100 * centerD n K t)^2 ≤ (γ * centerM n t)^2
  slope : -centerB n t ≤ 1/5 * centerQ n t
  curvature : 2 * centerQ n t * centerD n K t ≤ -γ * K * centerB n t
  price : n * (1 - tangentValue n c t) ≤ R.row.center

/-- These are the constants used by the loss inequalities, not interval
assumptions on derivatives or on the conditional chamber law. -/
theorem CenterSigns.bounds (h : CenterSigns n K c t R) (hn : 3 < (n : ℝ)) (hk : 0 < K)
    (ht : t ∈ band n) (ht₀ : 0 < t) (he : H n t = K * L n t) :
    93/100 ≤ tangentRoot n K t ∧ 55/100 ≤ tangentBeta n K c t ∧
    SignedTangent.slope n t ≤ 1/5 ∧
    2 ≤ tangentBeta n K c t * K * SignedTangent.slope n t * (K * tangentRoot n K t) := by
  obtain ⟨_,hq,hd,hl,hu,hβ⟩ := tangent_center_formulas hn hk ht ht₀ he c
  have hs := sqrt_pos.mpr hk
  have hm : 0 < centerM n t := by
    have hl' : 0 < tangentRoot n K t := mul_pos hs (L_pos hn ht)
    rw [hl] at hl'
    have hp := one_div_pos.mp hl'
    rw [mul_assoc] at hp
    exact pos_of_mul_pos_right hp hs.le
  change 0 < centerQ n t at hq
  change 0 < centerD n K t at hd
  change _ = -centerB n t / centerQ n t at hu
  rw [mul_assoc (tangentValue n c t)] at hβ
  change _ = tangentValue n c t * centerM n t / (√K * centerD n K t) at hβ
  rw [mul_assoc] at hl
  change _ = 1 / (√K * centerM n t) at hl
  have hu' : 0 ≤ -centerB n t := by
    have := mul_nonneg (slope_nonneg hn ht) hq.le
    rwa [hu, div_mul_cancel₀ _ hq.ne'] at this
  rw [hl,hu,hβ]
  refine ⟨(le_div_iff₀ (mul_pos hs hm)).mpr ?_, (le_div_iff₀ (mul_pos hs hd)).mpr ?_,
    (div_le_iff₀ hq).mpr h.slope, ?_⟩
  · apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow, mul_pow, sq_sqrt hk.le, one_pow, ← mul_assoc]
    exact h.root
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right h.lower hm.le)
    apply le_of_sq_le_sq _ (mul_pos h.positive hm).le
    rw [mul_pow, mul_pow, sq_sqrt hk.le, mul_left_comm, ← mul_pow]
    exact h.beta
  · have hγ : 2 * centerQ n t * centerD n K t ≤ tangentValue n c t * K * -centerB n t := by
      refine h.curvature.trans ?_
      rw [neg_mul, neg_mul, ← mul_neg]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.lower hk.le) hu'
    rw [show tangentValue n c t * centerM n t / (√K * centerD n K t) * K *
        (-centerB n t / centerQ n t) * (K * (1 / (√K * centerM n t))) =
        tangentValue n c t * K * -centerB n t / (centerQ n t * centerD n K t) by
      field_simp
      rw [sq_sqrt hk.le]]
    exact (le_div_iff₀ (mul_pos hq hd)).mpr (by rwa [← mul_assoc])

/-- Dividing by the dimension is done once; the two chamber averages
come from the same angular means that enter the tangent comparisons. -/
def meanCoordinate (m : Fin n → ℝ) := (∑ i, m i) / n

theorem meanCoordinate_spec (hn : 0 < (n:ℝ)) (m : Fin n → ℝ) :
    n * meanCoordinate m = ∑ i, m i := mul_div_cancel₀ _ hn.ne'

theorem regularPriceSum (hn : 3 < (n:ℝ)) (hk : 0 < K) (hkn : K < n) (c f₀ : ℝ) :
    (∑ i, (c * rayMean (regularForm n K) i - f₀)) = n * (c * regularPrice n K / n - f₀) := by
  have h : 1 < n := by exact_mod_cast (show 1 < (n:ℝ) by linarith)
  have hz : (n:ℝ) ≠ 0 := by linarith
  have hr : Continuous (regularForm n K) := by unfold regularForm; fun_prop
  rw [sum_sub_distrib, ← mul_sum, rayMean_sum hr (regular_integrable h hk hkn),
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, regularPrice, mul_sub, mul_div_cancel₀ _ hz]

end SphericalCovering.AngularLoss
