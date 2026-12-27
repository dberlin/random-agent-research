module

public import PachCap

/-! Quantitative choice of the even moment in §7.1. With `s = exp (u/2)`,
each logarithmic loss is paid for by a constant times `d/s`. -/

@[expose] public section
namespace PachSelection

open Real Filter

private theorem cap_even_order {y : ℝ} (hy : 0 < y) :
    ∃ m : ℕ, 0 < m ∧ Even m ∧ y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + 2 := by
  let m := 2 * ⌈y / 2⌉₊
  have h : y ≤ (m : ℝ) := by
    unfold m
    push_cast
    linarith only [Nat.le_ceil (y / 2)]
  refine ⟨m, by exact_mod_cast hy.trans_le h, even_two.mul_right _, h, ?_⟩
  unfold m
  push_cast
  linarith only [Nat.ceil_lt_add_one (show 0 ≤ y / 2 by positivity)]

private theorem cap_leverage_log {k m : ℕ} {d s : ℝ} (hd : (k : ℝ) + 1 = d)
    (hs : 1 ≤ s) (hsd : s ^ 2 ≤ d) (hl : log d ≤ 16000000000 * s)
    (hlo : d * s ^ 2 ≤ (m : ℝ)) (hhi : (m : ℝ) ≤ d * s ^ 2 + 2) :
    log (((d ^ 4) ^ 2 * capDimension (k + 1) m) ^ (d / (m : ℝ))) ≤
      160000000004 * (d / s) := by
  have hd1 : 1 ≤ d := by rw [← hd]; simp
  have hd0 : 0 < d := zero_lt_one.trans_le hd1
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hN := capDimension_pos (Nat.succ_pos k) m
  have hsize : d + m ≤ 4 * d ^ 2 := by
    nlinarith only [hhi, mul_le_mul_of_nonneg_left hsd hd0.le, hd1, sq_nonneg (d - 1)]
  have hlog : log (d + m) ≤ 32000000004 * s := by
    have h := log_le_log (by positivity) hsize
    rw [log_mul (by norm_num) (by positivity), log_pow] at h
    push_cast at h
    linarith only [h, hl, hs, log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]
  have hdim : log (capDimension (k + 1) m) ≤ d * (32000000004 * s) := by
    have h := log_le_log hN (capDimension_le (Nat.succ_pos k) m)
    rw [log_pow] at h
    push_cast at h
    rw [hd] at h
    exact h.trans (mul_le_mul_of_nonneg_left hlog hd0.le)
  have hbase : log ((d ^ 4) ^ 2 * capDimension (k + 1) m) ≤ 160000000004 * d * s := by
    rw [log_mul (by positivity) hN.ne', log_pow, log_pow]
    push_cast
    linarith only [hdim, hl, mul_le_mul_of_nonneg_right hd1 hs0.le]
  rw [log_rpow (by positivity)]
  calc
    _ ≤ (d / (m : ℝ)) * (160000000004 * d * s) :=
      mul_le_mul_of_nonneg_left hbase (by positivity)
    _ ≤ (d / (d * s ^ 2)) * (160000000004 * d * s) := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hd0.le (by positivity) hlo) (by positivity)
    _ = _ := by field_simp

private theorem cap_shift_log {k m : ℕ} {d s H : ℝ} (hd : (k : ℝ) + 1 = d)
    (hs : 1 ≤ s) (hsd : s ≤ d / s) (hl : log d ≤ 16000000000 * s)
    (hhi : (m : ℝ) ≤ d * s ^ 2 + 2) (hH : 0 < H) (hlog : log H ≤ d / s) :
    log (8 * d ^ 2 * H * exp 1 * d ^ 4 * (1 + (s ^ 4)⁻¹) ^ (k + m)) ≤
      96000000014 * (d / s) := by
  have hd1 : 1 ≤ d := by rw [← hd]; simp
  have hd0 : 0 < d := zero_lt_one.trans_le hd1
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hkm : ((k + m : ℕ) : ℝ) ≤ 4 * d * s ^ 2 := by
    have h1 : 1 ≤ s ^ 2 := one_le_pow₀ hs
    push_cast
    linarith only [hd, hhi, hd1, mul_le_mul_of_nonneg_left h1 hd0.le]
  have hpow : log ((1 + (s ^ 4)⁻¹) ^ (k + m)) ≤ 4 * (d / s) := by
    rw [log_pow]
    calc
      _ ≤ ((k + m : ℕ) : ℝ) * (s ^ 4)⁻¹ := mul_le_mul_of_nonneg_left
        (by linarith only [log_le_sub_one_of_pos (show 0 < 1 + (s ^ 4)⁻¹ by positivity)])
        (by positivity)
      _ ≤ (4 * d * s ^ 2) * (s ^ 4)⁻¹ := mul_le_mul_of_nonneg_right hkm (by positivity)
      _ = 4 * (d / s ^ 2) := by field_simp
      _ ≤ 4 * (d / s) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left hd0.le hs0 (by nlinarith only [hs])) (by norm_num)
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) hH.ne',
    log_mul (by norm_num) (by positivity), log_pow d, log_pow d, log_exp]
  push_cast
  linarith only [hpow, hl, hs, hsd, hlog, log_le_sub_one_of_pos (show (0 : ℝ) < 8 by norm_num)]

/-- One even moment works simultaneously for all admissible density costs `H`.
The constant here is uniform even in the small dimensions. -/
theorem cap_schedule : ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ k : ℕ in atTop,
    let d := (k : ℝ) + 1
    let x := Real.log d / 8
    let u := x / 1000000000
    let C := d ^ 4
    let h := Real.exp (-2 * u)
    let b := Real.exp (-(d ^ (-(1 / 8 : ℝ))))
    ∃ m : ℕ, 0 < m ∧ Even m ∧ ∀ H : ℝ, 0 < H → Real.log H ≤ d ^ (0.51 : ℝ) →
      Real.exp (-(A * d ^ (1 - (1 : ℝ) / 16000000000))) *
        (8 * d ^ 2 * H * Real.exp 1 * C * (1 + h) ^ (k + m)) *
        (C ^ 2 * capDimension (k + 1) m) ^ (d / (m : ℝ)) ≤
      b ^ k * Real.exp (-(10 * d * Real.exp (-u / 2))) := by
  refine ⟨300000000000, by norm_num, Eventually.of_forall fun k => ?_⟩
  intro d x u C h b
  let s := exp (u / 2)
  have hd : 1 ≤ d := by simp [d]
  have hd0 := zero_lt_one.trans_le hd
  have hs0 : 0 < s := exp_pos _
  have he : d ^ ((1 : ℝ) / 16000000000) = s := by
    rw [rpow_def_of_pos hd0]
    unfold s u x
    congr 1
    ring
  have hs : 1 ≤ s := he ▸ one_le_rpow hd (by norm_num : (0 : ℝ) ≤ 1 / 16000000000)
  have hD : d ^ (1 - (1 : ℝ) / 16000000000) = d / s := by
    rw [rpow_sub hd0, rpow_one, he]
  have hsd : s ≤ d / s := by
    rw [← hD, ← he]
    exact rpow_le_rpow_of_exponent_le hd (by norm_num)
  have hsq : s ^ 2 ≤ d := by rw [sq]; exact (le_div_iff₀ hs0).mp hsd
  have hl : log d ≤ 16000000000 * s := by
    have ht : u / 2 + 1 ≤ s := add_one_le_exp _
    unfold u x at ht
    linarith only [ht]
  have hh : h = (s ^ 4)⁻¹ := by
    unfold h s
    rw [← exp_nat_mul, ← exp_neg]
    congr 1
    push_cast
    ring
  have hu : exp (-u / 2) = s⁻¹ := by rw [neg_div, exp_neg]
  have hb : (k : ℝ) * d ^ (-(1 / 8 : ℝ)) ≤ d / s := by
    have ht : d ^ (-(1 / 8 : ℝ)) ≤ s⁻¹ := by
      rw [← he, ← rpow_neg hd0.le]
      exact rpow_le_rpow_of_exponent_le hd (by norm_num)
    rw [div_eq_mul_inv]
    exact mul_le_mul (show (k : ℝ) ≤ d by simp [d]) ht (by positivity) hd0.le
  obtain ⟨m, hm, hev, hlo, hhi⟩ := cap_even_order (show 0 < d * s ^ 2 by positivity)
  refine ⟨m, hm, hev, fun H hH hlog => ?_⟩
  have hlog' : log H ≤ d / s := by
    rw [← hD]
    exact hlog.trans (rpow_le_rpow_of_exponent_le hd (by norm_num))
  have h1 := cap_leverage_log (k := k) (d := d) rfl hs hsq hl hlo hhi
  have h2 := cap_shift_log (k := k) (d := d) rfl hs hsd hl hhi hH hlog'
  have hN := capDimension_pos (Nat.succ_pos k) m
  unfold C b
  rw [hh, hu, hD]
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (pow_pos (exp_pos _) k).ne' (exp_pos _).ne', log_pow (exp _), log_exp, log_exp,
    log_exp, show 10 * d * s⁻¹ = 10 * (d / s) by ring]
  linarith only [h1, h2, hb, hs, hsd]

end PachSelection
end
