module

public import FEI

/-! The large-cap scalar estimate in Theorem 2, in nats. -/

@[expose] public section
namespace FEI
open Real

private theorem log_ratio_bounds {h : ℝ} (hh : 0 < h) (hs : h ^ 2 ≤ 1 / 9) :
    let c := -log ((1-h)/(1+h))/h
    2 ≤ c ∧ c ≤ 2 + 11 / 12 * h ^ 2 := by
  have hl : h < 1 := by nlinarith
  have he : -log ((1-h)/(1+h)) = log ((1+h)/(1-h)) := by
    rw [← log_inv, inv_div]
  have lo := Real.sum_range_le_log_div hh.le hl 1
  have hi := Real.log_div_le_sum_range_add hh.le hl 2
  norm_num [Finset.sum_range_succ] at lo hi
  have tail : h ^ 5 / (1 - h ^ 2) ≤ h ^ 3 / 8 := by
    rw [div_le_iff₀ (by linarith : 0 < 1 - h ^ 2)]
    linarith only [mul_le_mul_of_nonneg_left hs (pow_nonneg hh.le 3)]
  dsimp only
  rw [he, le_div_iff₀ hh, div_le_iff₀ hh]
  constructor
  · linarith only [lo]
  · linarith only [hi, tail]

/-- Compare the positive root of `y (y + c) = c M` with a trial value.
Using `c ≥ 2` on the left avoids separate estimates for the two square roots. -/
private theorem envelope_trial {M c t : ℝ} (ht : 2 ≤ t) (hts : t ^ 2 = 2 * M)
    (hc : 2 ≤ c) (hu : (c - 2) * M ≤ 1 / 5) :
    envelope c M (-c) ≤ t - 1 + 3 / 5 * (1 / t) := by
  have ht0 : 0 < t := by linarith
  let y := t - 1 + 3 / 5 * (1 / t)
  have hy : 0 ≤ y := add_nonneg (by linarith) (by positivity)
  have hty : t * (1 / t) = 1 := by field_simp
  have hquad : c * M ≤ y * (y + c) := by
    calc
      _ ≤ y * (y + 2) := by
        unfold y
        linarith only [hts, hu, hty, sq_nonneg (1 / t)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hy
  have hb : √((-c)^2 + 4*c*M) ≤ 2*y + c := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · linarith
    · linarith only [hquad]
  change (-c + √((-c)^2 + 4*c*M)) / 2 ≤ y
  linarith only [hb]

private theorem trial_cost {M t : ℝ} (hm : 0 < M) (ht : 2 ≤ t) (hts : t ^ 2 = 2*M) :
    (1 + 1/M) * (t - 1 + 3 / 5 * (1 / t)) + 1 ≤ t + min 1 (1.8446 / √M) := by
  have ht0 : 0 < t := by linarith
  let u := 1 / t
  have hu : 0 < u := by unfold u; positivity
  have hu' : u ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) ht
  have he : 1 / M = 2 * u ^ 2 := by
    unfold u
    rw [div_pow, hts]
    field_simp
  have hut : u * t = 1 := by unfold u; field_simp
  have hs : 13 / 5 * u ≤ 1.8446 / √M := by
    have hr : 0 < √M := Real.sqrt_pos.mpr hm
    unfold u
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ ht0 hr]
    nlinarith only [Real.sq_sqrt hm.le, hts, hm, ht0, hr]
  calc
    _ = t + (13 / 5 * u - 2 * u ^ 2 + 6 / 5 * u ^ 3) := by
      rw [he]
      change (1 + 2 * u ^ 2) * (t - 1 + 3 / 5 * u) + 1 = _
      linarith only [congrArg (u * ·) hut]
    _ ≤ t + (13 / 5 * u - 7 / 5 * u ^ 2) := by
      linarith only [mul_le_mul_of_nonneg_left hu' (sq_nonneg u)]
    _ ≤ _ := by
      gcongr
      apply le_min
      · linarith only [hu', sq_nonneg (u - 1 / 2)]
      · linarith only [hs, sq_nonneg u]

/-- Theorem 2, large caps: one tilt meets concavity and both entropy bounds. -/
theorem large_constants {M : ℝ} (hm : 2 < M) :
    ∃ h : ℝ, 0 < h ∧ h < 1 ∧
      let c := -Real.log ((1-h)/(1+h))/h
      0 < c ∧ kappa ≤ h * Real.sqrt (c*M) ∧
        (1 + 1/M) * envelope c M (-c) + 1 ≤ Real.sqrt (2*M) + min 1 (1.8446 / Real.sqrt M) := by
  have hm0 : 0 < M := by linarith
  let t := √(2*M)
  have hts : t ^ 2 = 2*M := Real.sq_sqrt (by positivity)
  have ht : 2 ≤ t := by nlinarith [show 0 ≤ t from Real.sqrt_nonneg _]
  have ht0 : 0 < t := by linarith
  have hk : 0 < kappa := by unfold kappa; positivity
  let h := kappa / t
  have hh : 0 < h := div_pos hk ht0
  have hht : h * t = kappa := div_mul_cancel₀ _ ht0.ne'
  have hs : h ^ 2 * M = 27 / 128 := by
    have he := congrArg (fun x : ℝ => x ^ 2) hht
    change (h * t) ^ 2 = kappa ^ 2 at he
    rw [mul_pow, hts] at he
    have hk2 : kappa ^ 2 = 27 / 64 := by
      rw [kappa, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
      norm_num
    linarith only [he, hk2]
  have hs' : h ^ 2 ≤ 1/9 := by nlinarith [mul_le_mul_of_nonneg_left hm.le (sq_nonneg h)]
  let c := -log ((1-h)/(1+h))/h
  obtain ⟨hc, hu⟩ := log_ratio_bounds hh hs'
  change 2 ≤ c at hc
  change c ≤ 2 + 11 / 12 * h ^ 2 at hu
  refine ⟨h, hh, by nlinarith, show 0 < c by linarith, ?_, ?_⟩
  · rw [← hht]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hc hm0.le)) hh.le
  · have hcm : (c - 2) * M ≤ 1 / 5 := by
      linarith only [hs, mul_le_mul_of_nonneg_right hu hm0.le]
    refine le_trans ?_ (trial_cost hm0 ht hts)
    have hb := envelope_trial ht hts hc hcm
    exact add_le_add_left (mul_le_mul_of_nonneg_left hb (by positivity)) _

#print axioms large_constants

end FEI
