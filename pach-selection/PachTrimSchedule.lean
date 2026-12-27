module

public import Mathlib

/-! # A simultaneous schedule for the shift box and the trimming tail -/

@[expose] public section
namespace PachSelection

open Filter Real

private theorem trim_box_volume {d : ℝ} {k : ℕ} (he : d = (k : ℝ) + 1)
    (hd : 2 ≤ d) (hl : 4 * log d ≤ d) : d * (1 - 4 * log d / d) ^ k ≤ 1 / 2 := by
  have hp : 0 < d := by linarith only [hd]
  have hx := log_nonneg (show 1 ≤ d by linarith only [hd])
  have hb : 0 ≤ 1 - 4 * log d / d := sub_nonneg.mpr ((div_le_one hp).mpr hl)
  have h : 1 - 4 * log d / d ≤ exp (-(4 * log d / d)) := by
    linarith only [add_one_le_exp (-(4 * log d / d))]
  have hpow := pow_le_pow_left₀ hb h k
  rw [← exp_nat_mul] at hpow
  have hex : (k : ℝ) * -(4 * log d / d) ≤ -(2 * log d) := by
    field_simp
    linarith only [mul_nonneg (show 0 ≤ 2 * (k : ℝ) - d by linarith only [hd, he]) hx]
  refine (mul_le_mul_of_nonneg_left (hpow.trans (exp_le_exp.mpr hex)) hp.le).trans ?_
  rw [exp_neg, show exp (2 * log d) = d ^ 2 by rw [two_mul, exp_add, exp_log hp, sq]]
  field_simp
  linarith only [hd]

private theorem trim_box_margin {r L d b : ℝ} (hr : 2 ≤ r) (hd : 4 * r ≤ d)
    (hl : 1 ≤ L) (hlr : 128 * L ≤ r) (hb : b = exp (-r⁻¹)) :
    b + b / d + 2 * (r ^ 2)⁻¹ * ((1 + b * L) / (1 - (r ^ 2)⁻¹)) < 1 := by
  have hr0 : 0 < r := by linarith only [hr]
  have hd0 : 0 < d := by linarith only [hd, hr]
  have hb0 : 0 < b := hb.symm ▸ exp_pos _
  have hb1 : b ≤ 1 := by rw [hb]; exact exp_le_one_iff.mpr (by simp [hr0.le])
  have hm : b ≤ 1 - 1 / (2 * r) := by
    rw [hb, exp_neg]
    refine (inv_anti₀ (by positivity : 0 < r⁻¹ + 1) (add_one_le_exp _)).trans ?_
    field_simp
    linarith only [hr]
  have hsmall : b / d ≤ 1 / (4 * r) :=
    (div_le_div_of_nonneg_right hb1 hd0.le).trans (one_div_le_one_div_of_le (by positivity) hd)
  have hhalf : (1 : ℝ) / 2 ≤ 1 - (r ^ 2)⁻¹ := by
    field_simp
    nlinarith only [hr]
  have hden : (1 + b * L) / (1 - (r ^ 2)⁻¹) ≤ 4 * L := by
    have hl0 : 0 < L := by linarith only [hl]
    refine (div_le_div_of_nonneg_left (by positivity) (by norm_num) hhalf).trans ?_
    linarith only [hl, mul_le_mul_of_nonneg_right hb1 hl0.le]
  have hcost : 2 * (r ^ 2)⁻¹ * ((1 + b * L) / (1 - (r ^ 2)⁻¹)) ≤ 1 / (8 * r) := by
    refine (mul_le_mul_of_nonneg_left hden (by positivity : 0 ≤ 2 * (r ^ 2)⁻¹)).trans ?_
    field_simp
    linarith only [hlr, hl]
  linarith only [hm, hsmall, hcost, show 0 < 1 / r by positivity,
    show 1 / (2*r) = (1/r)/2 by ring, show 1 / (4*r) = (1/r)/4 by ring,
    show 1 / (8*r) = (1/r)/8 by ring]

private theorem trim_exp_tail {d r P : ℝ} (hd : 2 ≤ d) (hr : 1 ≤ r) (he : d = r ^ 8)
    (hp : 0 < P) (hP : P ≤ 4 * log d) (hx : 1 ≤ log d)
    (hg : 1000000 * log d ^ 5 ≤ r) :
    2 * d * exp (-((d * r ^ 2)⁻¹ / 2)^2 / (2 * (d * ((P / d)^2)^2))) ≤ d ^ (-7 : ℤ) := by
  have hd0 : 0 < d := by linarith only [hd]
  have hr0 : 0 < r := by linarith only [hr]
  have hx0 : 0 < log d := by linarith only [hx]
  have eq : -((d * r ^ 2)⁻¹ / 2)^2 / (2 * (d * ((P / d)^2)^2)) =
      -(r ^ 4 / (8 * P ^ 4)) := by
    rw [he]
    field_simp
    ring
  have ht : 9 * log d ≤ r ^ 4 / (8 * P ^ 4) := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ 9 * log d * (8 * (4 * log d) ^ 4) := by gcongr
      _ = 18432 * log d ^ 5 := by ring
      _ ≤ r := by linarith only [hg, pow_nonneg hx0.le 5]
      _ ≤ _ := le_self_pow₀ hr (by norm_num)
  rw [eq]
  refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg ht)) (by positivity : 0 ≤ 2*d)).trans ?_
  have h9 : exp (9 * log d) = d ^ 9 := by
    rw [← exp_log hd0]
    rw [log_exp, ← exp_nat_mul]
    norm_num
  rw [exp_neg, h9, zpow_neg, zpow_ofNat]
  field_simp
  linarith only [hd]

private theorem trim_charge {d : ℝ} (hd : 16 ≤ d) :
    d * (1 / d ^ 4 + 1 / (2 * d) + 3 * d ^ (-7 : ℤ)) < 1 := by
  have hd0 : 0 < d := by linarith only [hd]
  have h1 : 1 ≤ d := by linarith only [hd]
  have he : d * (1 / d ^ 4 + 1 / (2 * d) + 3 * d ^ (-7 : ℤ)) =
      1 / d ^ 3 + 1 / 2 + 3 * (1 / d ^ 6) := by
    rw [zpow_neg, zpow_ofNat]
    field_simp
  rw [he]
  have ha := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 16)
    (hd.trans (le_self_pow₀ h1 (by norm_num : (3:ℕ) ≠ 0)))
  have hb := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 16)
    (hd.trans (le_self_pow₀ h1 (by norm_num : (6:ℕ) ≠ 0)))
  linarith only [ha, hb]

/-- Every inequality is for the same dimension and the same shift parameters. -/
theorem eventually_trim_schedule : ∀ᶠ k : ℕ in atTop,
    let d := (k : ℝ) + 1
    let L := 4 * log d
    let b := exp (-(d ^ (-(1/8:ℝ))))
    let a := b*L/d
    let B := b/d
    let c := d ^ (-(5/4:ℝ))
    let t := d ^ (-3:ℤ)
    let ε := d ^ (-7:ℤ)
    let C := d^4
    1 < L ∧ L ≤ d ∧ d*(1-L/d)^k ≤ 1/2 ∧ 0 < b ∧ b ≤ 1 ∧ 0 ≤ a ∧ 0 ≤ B ∧ 0 ≤ c ∧
    d*c < 1 ∧ d*B+B+2*d*c*((1+d*a)/(1-d*c))<1 ∧ d*a*t ≤ c/2 ∧
    2*d*exp (-(c/2)^2/(2*(d*(a^2)^2))) ≤ ε ∧ d*(1/C+1/(2*d)+3*ε)<1 := by
  have ht : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hg := (isLittleO_log_rpow_rpow_atTop 5 (show 0 < (1 / 8 : ℝ) by norm_num)).bound
    (show (0 : ℝ) < 1 / 1000000 by norm_num)
  filter_upwards [ht.eventually hg, (tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1)]
    with k hg' hx
  intro d L b a B c t ε C
  change 1 ≤ log d at hx
  have hd0 : 0 < d := by unfold d; positivity
  have hx0 : 0 < log d := zero_lt_one.trans_le hx
  let r := d ^ (1 / 8 : ℝ)
  have hg1 : 1000000 * log d ^ 5 ≤ r := by
    change ‖log d ^ (5 : ℝ)‖ ≤ 1 / 1000000 * ‖r‖ at hg'
    have hr0 : 0 < r := by unfold r; positivity
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, rpow_natCast, Real.norm_of_nonneg
      (by positivity), Real.norm_of_nonneg hr0.le] at hg'
    linarith only [hg']
  have hl : 1 < L := by unfold L; linarith only [hx]
  have hlr : 128 * L ≤ r := by
    unfold L
    linarith only [hg1, hx, le_self_pow₀ hx (by norm_num : (5 : ℕ) ≠ 0)]
  have hr : 2 ≤ r := by linarith only [hlr, hl]
  have hr1 : 1 ≤ r := by linarith only [hr]
  have hr0 : 0 < r := by linarith only [hr]
  have he : d = r ^ 8 := by
    unfold r
    simpa only [one_div, Nat.cast_ofNat] using
      (rpow_inv_natCast_pow hd0.le (by norm_num : (8 : ℕ) ≠ 0)).symm
  have hd : 4 * r ≤ d := by
    rw [he, show r^8 = r^7*r by ring]
    exact mul_le_mul_of_nonneg_right ((by nlinarith only [hr] : 4 ≤ r^2).trans
      (pow_le_pow_right₀ hr1 (by norm_num : 2 ≤ (7 : ℕ)))) hr0.le
  have hl' : L ≤ d := by linarith only [hlr, hd, hl]
  have hd' : 16 ≤ d := by linarith only [hlr, hd, hl]
  have hb : b = exp (-r⁻¹) := by unfold b r; rw [rpow_neg hd0.le]
  have hb0 : 0 < b := exp_pos _
  have hb1 : b ≤ 1 := by rw [hb]; exact exp_le_one_iff.mpr (by simp [hr0.le])
  have hc : c = (d * r ^ 2)⁻¹ := by
    unfold c r
    rw [rpow_neg hd0.le, ← rpow_mul_natCast hd0.le, ← rpow_one_add' hd0.le (by norm_num)]
    norm_num
  have hdc : d * c = (r ^ 2)⁻¹ := by rw [hc]; field_simp
  have ha : d * a = b * L := mul_div_cancel₀ _ hd0.ne'
  have hP := mul_le_of_le_one_left (show 0 ≤ L by linarith only [hl]) hb1
  have hP' : 0 < b * L := mul_pos hb0 (zero_lt_one.trans hl)
  refine ⟨hl, hl', trim_box_volume rfl (by linarith only [hd']) hl', hb0, hb1,
    div_nonneg hP'.le hd0.le, div_nonneg hb0.le hd0.le, by rw [hc]; positivity, ?_, ?_, ?_,
    ?_, trim_charge hd'⟩
  · rw [hdc, inv_lt_one₀ (by positivity)]
    nlinarith only [hr]
  · rw [ha, show d * B = b from mul_div_cancel₀ _ hd0.ne', mul_assoc 2 d c, hdc]
    exact trim_box_margin hr hd hl.le hlr hb
  · rw [ha, hc, show t = d ^ (-3:ℤ) from rfl, zpow_neg, zpow_ofNat]
    refine (mul_le_mul_of_nonneg_right (hP.trans hl') (by positivity : 0 ≤ (d^3)⁻¹)).trans ?_
    field_simp
    rw [he]
    linarith only [mul_le_mul_of_nonneg_right
      (hr.trans (le_self_pow₀ hr1 (by norm_num : (6 : ℕ) ≠ 0))) (sq_nonneg r)]
  · rw [hc]
    exact trim_exp_tail (by linarith only [hd']) hr1 he hP' hP hx hg1

end PachSelection
