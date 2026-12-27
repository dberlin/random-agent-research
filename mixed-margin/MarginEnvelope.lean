module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace MixedMargin.Envelope

noncomputable section

/-- The exceptional fraction minimizing the one-sided loss at budget `x`. -/
def s (x : ℝ) : ℝ := Real.sqrt (1 + 3 * x) - 1

/-- Squared scalar envelope for the normalized trace bound. -/
def R2 (x : ℝ) : ℝ := (1 - s x) ^ 2 * (1 + s x / 2)

variable {b c x h k : ℝ}

@[simp] theorem s_zero : s 0 = 0 := by simp [s]

@[simp] theorem s_one : s 1 = 1 := by
  have he : Real.sqrt 4 = 2 := by
    nlinarith [Real.sqrt_nonneg 4, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 4)]
  norm_num [s, he]

@[simp] theorem R2_zero : R2 0 = 1 := by simp [R2]

@[simp] theorem R2_one : R2 1 = 0 := by simp [R2]

theorem s_mono (hcx : c ≤ x) : s c ≤ s x := by
  exact sub_le_sub (Real.sqrt_le_sqrt (by linarith : 1 + 3 * c ≤ 1 + 3 * x)) le_rfl

theorem s_nonneg (hx : 0 ≤ x) : 0 ≤ s x := by simpa using s_mono hx

theorem s_param (hx : 0 ≤ x) : x = s x * (2 + s x) / 3 := by
  unfold s
  linarith only [Real.sq_sqrt (by positivity : 0 ≤ 1 + 3 * x)]

theorem one_sub_param (hx : 0 ≤ x) : 1 - x = (1 - s x) * (3 + s x) / 3 := by
  linarith only [s_param hx]

theorem s_lt_one (hx : 0 ≤ x) (hx1 : x < 1) : s x < 1 := by
  have hs := s_nonneg hx
  by_contra! hn
  nlinarith only [s_param hx, hx1, hn, sq_nonneg (s x - 1)]

theorem s_pos (hx : 0 < x) : 0 < s x := by
  exact lt_of_le_of_ne (s_nonneg hx.le) fun he => by
    have hp := s_param hx.le
    rw [← he] at hp
    linarith

theorem R2_nonneg (hx : 0 ≤ x) : 0 ≤ R2 x := by
  have := s_nonneg hx
  unfold R2
  positivity

theorem R2_pos (hx : 0 ≤ x) (hx1 : x < 1) : 0 < R2 x := by
  have := s_nonneg hx
  have := sub_pos.mpr (s_lt_one hx hx1)
  unfold R2
  positivity

/-- The double root `b = s c` gives the sharp lower bound after clearing denominators. -/
theorem cubic_gap (hc : 0 ≤ c) (b : ℝ) :
    c * (1 - b) ^ 3 - R2 c * (c - b ^ 2) =
      (b - s c) ^ 2 * (2 + s c) * ((1 - s c) * (3 + s c) + 2 * s c * (1 - b)) / 6 := by
  unfold R2
  generalize hs : s c = t
  have he := s_param hc
  rw [hs] at he
  rw [he]
  ring

/-- The double root is feasible and attains equality for an interior budget. -/
theorem optimizer (hx : 0 < x) (hx1 : x < 1) :
    s x ^ 2 < x ∧ R2 x * (1 - s x ^ 2 / x) = (1 - s x) ^ 3 := by
  constructor
  · linarith only [s_param hx.le, mul_pos (s_pos hx) (sub_pos.mpr (s_lt_one hx.le hx1))]
  · have he := cubic_gap hx.le (s x)
    rw [sub_self, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_mul, zero_div] at he
    field_simp
    linarith only [he]

/-- Two simultaneous costs of the same exceptional set. At zero budget the
exceptional fraction is also zero, so the original inequality is used directly. -/
theorem side_bounds (hc : 0 ≤ c) (hc1 : c < 1) (hb : b < 1)
    (hbc : b ^ 2 < c ∨ b = 0 ∧ c = 0)
    (hh : (1 - b) ^ 3 ≤ h ^ 2 * (1 - b ^ 2 / c)) :
    (1 - b) * (1 - c) ≤ h ^ 2 ∧ R2 c ≤ h ^ 2 := by
  rcases hbc with hbc | ⟨rfl, rfl⟩
  · have hc0 := lt_of_le_of_lt (sq_nonneg b) hbc
    have hclear : c * (1 - b) ^ 3 ≤ h ^ 2 * (c - b ^ 2) := by
      calc
        _ ≤ c * (h ^ 2 * (1 - b ^ 2 / c)) := mul_le_mul_of_nonneg_left hh hc
        _ = _ := by field_simp
    have hb0 := sub_pos.mpr hb
    constructor
    · apply le_of_mul_le_mul_right _ (sub_pos.mpr hbc)
      linarith only [hclear, mul_nonneg hb0.le (sq_nonneg (b - c))]
    · apply le_of_mul_le_mul_right _ (sub_pos.mpr hbc)
      refine le_trans (sub_nonneg.mp ?_) hclear
      rw [cubic_gap hc]
      have hs := s_nonneg hc
      have hs1 := sub_pos.mpr (s_lt_one hc hc1)
      positivity
  · simpa using hh

/-- The coefficient of `(1-x)²` decreases with the budget. -/
theorem R2_ratio_antitone (hc : 0 ≤ c) (hcx : c ≤ x) (hx : x < 1) :
    R2 x / (1 - x) ^ 2 ≤ R2 c / (1 - c) ^ 2 := by
  have hc1 := sub_pos.mpr (hcx.trans_lt hx)
  have hx1 := sub_pos.mpr hx
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  apply sub_nonneg.mp
  rw [one_sub_param hc, one_sub_param (hc.trans hcx)]
  have hsc := s_nonneg hc
  have hsx := s_nonneg (hc.trans hcx)
  have hdiff := sub_nonneg.mpr (s_mono hcx)
  unfold R2
  calc
    _ = (1 - s c) ^ 2 * (1 - s x) ^ 2 * (s x - s c) *
        (3 + 2 * (s x + s c) + s x * s c) / 18 := by ring
    _ ≥ 0 := by positivity

/-- Spending part of the budget on exceptional rows cannot improve on spending it all. -/
theorem side (hc : 0 ≤ c) (hcx : c ≤ x) (hx : x < 1) (hb : b < 1)
    (hbc : b ^ 2 < c ∨ b = 0 ∧ c = 0)
    (hh : (1 - b) ^ 3 ≤ h ^ 2 * (1 - b ^ 2 / c))
    (hk : k ^ 2 ≤ (1 - b) * (x - c)) : R2 x ≤ h ^ 2 - k ^ 2 := by
  have hc1 := sub_pos.mpr (hcx.trans_lt hx)
  have hx1 := sub_pos.mpr hx
  obtain ⟨hcost, hmin⟩ := side_bounds hc (hcx.trans_lt hx) hb hbc hh
  have hratio := (div_le_div_iff₀ (by positivity) (by positivity)).mp
    (R2_ratio_antitone hc hcx hx)
  have hspent : h ^ 2 * (1 - x) ≤ (h ^ 2 - k ^ 2) * (1 - c) := by
    linarith only [mul_le_mul_of_nonneg_right hk hc1.le,
      mul_le_mul_of_nonneg_right hcost (sub_nonneg.mpr hcx)]
  apply le_of_mul_le_mul_right _ (pow_pos hc1 2)
  calc
    _ ≤ R2 c * (1 - x) ^ 2 := hratio
    _ ≤ h ^ 2 * (1 - x) ^ 2 := mul_le_mul_of_nonneg_right hmin (sq_nonneg _)
    _ ≤ h ^ 2 * (1 - x) * (1 - c) := by
      rw [sq (1 - x), ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ (h ^ 2 - k ^ 2) * (1 - c) ^ 2 := by
      rw [sq (1 - c), ← mul_assoc (h ^ 2 - k ^ 2)]
      exact mul_le_mul_of_nonneg_right hspent hc1.le

/-- Reverse Cauchy with a common squared lower bound. No signs are needed for `k,k'`. -/
theorem reverse_cauchy {h' k' r : ℝ} (hr : 0 ≤ r) (hh : 0 ≤ h) (hh' : 0 ≤ h')
    (hl : r ≤ h ^ 2 - k ^ 2) (hr' : r ≤ h' ^ 2 - k' ^ 2) :
    r ≤ h * h' - k * k' := by
  apply le_sub_iff_add_le.mpr
  apply le_of_sq_le_sq _ (mul_nonneg hh hh')
  calc
    _ ≤ (r + k ^ 2) * (r + k' ^ 2) := by
      linarith only [mul_nonneg hr (sq_nonneg (k - k'))]
    _ ≤ h ^ 2 * h' ^ 2 := mul_le_mul (le_sub_iff_add_le.mp hl)
      (le_sub_iff_add_le.mp hr') (by positivity) (sq_nonneg _)
    _ = _ := (mul_pow _ _ _).symm

theorem two_sides {b' c' h' k' : ℝ} (hx : x < 1)
    (hc : 0 ≤ c) (hcx : c ≤ x) (hb : b < 1) (hbc : b ^ 2 < c ∨ b = 0 ∧ c = 0)
    (hh0 : 0 ≤ h) (hh : (1 - b) ^ 3 ≤ h ^ 2 * (1 - b ^ 2 / c))
    (hk : k ^ 2 ≤ (1 - b) * (x - c))
    (hc' : 0 ≤ c') (hcx' : c' ≤ x) (hb' : b' < 1) (hbc' : b' ^ 2 < c' ∨ b' = 0 ∧ c' = 0)
    (hh0' : 0 ≤ h') (hh' : (1 - b') ^ 3 ≤ h' ^ 2 * (1 - b' ^ 2 / c'))
    (hk' : k' ^ 2 ≤ (1 - b') * (x - c')) : R2 x ≤ h * h' - k * k' :=
  reverse_cauchy (R2_nonneg (hc.trans hcx)) hh0 hh0'
    (side hc hcx hx hb hbc hh hk) (side hc' hcx' hx hb' hbc' hh' hk')

/-- Tangent at rank zero. -/
theorem linear_le_R2 (hx : 0 ≤ x) : 1 - 9 * x / 4 ≤ R2 x := by
  have hs := s_nonneg hx
  unfold R2
  linarith only [s_param hx, sq_nonneg (s x), pow_nonneg hs 3]

/-- Sharp quadratic coefficient at the upper endpoint. -/
theorem quadratic_le_R2 (hx : 0 ≤ x) (hx1 : x ≤ 1) : 27 / 32 * (1 - x) ^ 2 ≤ R2 x := by
  have hs := s_nonneg hx
  have hs1 : 0 ≤ 1 - s x := sub_nonneg.mpr (by simpa using s_mono hx1)
  rw [one_sub_param hx]
  unfold R2
  linarith only [show 0 ≤ (1 - s x) ^ 3 * (5 + 3 * s x) by positivity]

/-- Uniform upper bound on all thresholds, before optimizing. -/
theorem werby_le {u : ℝ} (hx : 0 ≤ x) (hu : 0 < u) (hu1 : u < 1) :
    (1 - u) * max (1 - x / Real.sqrt u) 0 ≤ (1 - x) ^ 2 / (1 + x) := by
  have ht := Real.sqrt_pos.mpr hu
  have ht1 : Real.sqrt u ≤ 1 := by simpa using Real.sqrt_le_sqrt hu1.le
  have hy := div_nonneg hx ht.le
  rcases le_total (1 - x / Real.sqrt u) 0 with h | h
  · rw [max_eq_right h, mul_zero]
    positivity
  rw [max_eq_left h]
  apply (le_div_iff₀ (by positivity)).mpr
  let t := Real.sqrt u
  let y := x / t
  have he : x = t * y := (mul_div_cancel₀ x ht.ne').symm
  have hu' : u = t ^ 2 := (Real.sq_sqrt hu.le).symm
  change (1 - u) * (1 - y) * (1 + x) ≤ (1 - x) ^ 2
  rw [he, hu']
  have hprod := mul_nonneg (mul_nonneg (sub_nonneg.mpr hu1.le) h)
    (mul_nonneg hy (sub_nonneg.mpr ht1))
  change 0 ≤ (1 - u) * (1 - y) * (y * (1 - t)) at hprod
  rw [hu'] at hprod
  linarith only [hprod, sq_nonneg (t - y)]

/-- The uniform comparison is strict at every interior rank. -/
theorem comparison_lt_R2 (hx : 0 < x) (hx1 : x < 1) : (1 - x) ^ 2 / (1 + x) < R2 x := by
  have hs := s_pos hx
  have hs1 := sub_pos.mpr (s_lt_one hx.le hx1)
  apply (div_lt_iff₀ (by positivity)).mpr
  rw [one_sub_param hx.le, R2]
  have he : 1 + x = 1 + s x * (2 + s x) / 3 := congrArg (1 + ·) (s_param hx.le)
  rw [he]
  linarith only [show 0 < (1 - s x) ^ 2 * s x * (9 + 10 * s x + 3 * s x ^ 2) by positivity]

theorem werby_lt_R2 {u : ℝ} (hx : 0 < x) (hx1 : x < 1) (hu : 0 < u) (hu1 : u < 1) :
    (1 - u) * max (1 - x / Real.sqrt u) 0 < R2 x :=
  (werby_le hx.le hu hu1).trans_lt (comparison_lt_R2 hx hx1)

theorem werby_sup_lt_R2 (hx : 0 < x) (hx1 : x < 1) :
    sSup ((fun u : ℝ => (1 - u) * max (1 - x / Real.sqrt u) 0) '' Set.Ioo 0 1) < R2 x := by
  refine lt_of_le_of_lt (csSup_le ?_ ?_) (comparison_lt_R2 hx hx1)
  · exact ⟨_, 1 / 2, by norm_num, rfl⟩
  · rintro _ ⟨u, ⟨hu, hu1⟩, rfl⟩
    exact werby_le hx.le hu hu1

end

end MixedMargin.Envelope
