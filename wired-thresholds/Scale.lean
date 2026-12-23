import Modes

/-! # Uniform choice of the cut and all scale inequalities -/
namespace WiredThresholds
open Filter Real
noncomputable section

/-- Fraction of the row count reserved for the parity budget. -/
def fraction : ℝ := log (81 / 80) / 100

lemma fraction_pos : 0 < fraction := div_pos (log_pos (by norm_num)) (by norm_num)

lemma fraction_small : fraction ≤ 1 / 100 := by
  unfold fraction
  linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 81 / 80 by norm_num)]

lemma rootLog_tendsto : Tendsto rootLog atTop atTop := by
  apply tendsto_sqrt_atTop.comp
  apply tendsto_log_atTop.comp
  exact tendsto_atTop_mono (f := id) (fun n => by change n ≤ n + 2; linarith) tendsto_id

lemma rootLog_sq {n : ℝ} (hn : 1 ≤ n) : rootLog n ^ 2 = log (n + 2) :=
  sq_sqrt (log_nonneg (by linarith))

/-- Uniform in the cost below the target power: the available exponent
beats an arbitrary fixed stretched-log loss times the logarithm. -/
lemma eventually_gain (K a : ℝ) : ∀ᶠ n : ℝ in atTop, ∀ U : ℝ,
    0 ≤ U → U ≤ n ^ ((4 : ℝ) / 3) →
    K * exp (a * rootLog n) * rootLog n ^ 2 < n ^ 2 / (n + U) := by
  filter_upwards [eventually_ge_atTop (2 : ℝ), rootLog_tendsto.eventually (eventually_ge_atTop 1),
    rootLog_tendsto.eventually (eventually_ge_atTop (8 * a)),
    rootLog_tendsto.eventually (eventually_gt_atTop (256 * K))] with n hn h1 ha hK U hu hpow
  let D := rootLog n
  have hn' : 0 < n := by linarith
  have hD : D ^ 2 = log (n + 2) := rootLog_sq (by linarith)
  have hd : D ^ 2 ≤ 2 * log n := by
    rw [hD, ← show log (n ^ 2) = 2 * log n by rw [log_pow]; norm_num]
    exact log_le_log (by positivity) (by nlinarith)
  have he : 2 * K * D ^ 2 < exp (D ^ 2 / 8) := by
    have h := pow_div_factorial_le_exp (D ^ 2 / 8) (by positivity) 2
    norm_num [Nat.factorial] at h
    have hlarge : 256 * K < D ^ 2 := lt_of_lt_of_le hK (by change D ≤ D ^ 2; nlinarith)
    linarith [mul_lt_mul_of_pos_right hlarge (show 0 < D ^ 2 by nlinarith)]
  have ht : 2 * (K * exp (a * D) * D ^ 2) < √n := by
    calc
      _ = exp (a * D) * (2 * K * D ^ 2) := by ring
      _ < exp (a * D) * exp (D ^ 2 / 8) := mul_lt_mul_of_pos_left he (exp_pos _)
      _ ≤ exp (log n / 2) := by
        rw [← exp_add, exp_le_exp]
        have : 8 * a * D ≤ D * D := mul_le_mul_of_nonneg_right ha (by linarith : 0 ≤ D)
        nlinarith
      _ = _ := by rw [exp_half, exp_log hn']
  have hU : U ≤ n * √n := by
    rw [sqrt_eq_rpow, ← Real.rpow_one n, ← Real.rpow_mul hn'.le, one_mul]
    rw [← Real.rpow_add hn']
    exact hpow.trans (rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  have hs : 1 ≤ √n := by rw [Real.one_le_sqrt]; linarith
  refine lt_of_lt_of_le (show K * exp (a * D) * D ^ 2 < √n / 2 by linarith) ?_
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ √n / 2 * (n * √n + n * √n) := by gcongr; exact le_mul_of_one_le_right hn'.le hs
    _ = n * (√n) ^ 2 := by ring
    _ = _ := by rw [sq_sqrt hn'.le, sq]

/-- The integer union bound for the actual number of modes. -/
lemma layout_budget {n : ℝ} {k b F : ℕ} (hn : 1 ≤ n) (hF : (F : ℝ) ≤ n ^ 2)
    (hk : 2 ≤ fraction * k) (hl : 2 * log n ≤ fraction * k) (hb : (b : ℝ) ≤ fraction * k) :
    0 < k / 12 ∧ F * 2 ^ b * 80 ^ (k / 12) < 81 ^ (k / 12) := by
  have hk' : (200 : ℝ) ≤ k := by
    linarith [mul_le_mul_of_nonneg_right fraction_small (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hkn : 200 ≤ k := by exact_mod_cast hk'
  have hj : (k : ℝ) ≤ 24 * (↑(k / 12) : ℝ) := by exact_mod_cast (show k ≤ 24 * (k / 12) by omega)
  refine ⟨by omega, ?_⟩
  have h : (F : ℝ) * 2 ^ b * 80 ^ (k / 12) < 81 ^ (k / 12) := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hF (by positivity)) (by positivity)) ?_
    rw [← Real.log_lt_log_iff (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_pow, log_pow, log_pow, log_pow]
    have ha : fraction = (log 81 - log 80) / 100 := by
      rw [fraction, log_div (by norm_num) (by norm_num)]
    have hj' := mul_le_mul_of_nonneg_left hj fraction_pos.le
    rw [ha] at hj' hk hl hb
    push_cast
    linarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num))
      (Nat.cast_nonneg b : (0:ℝ) ≤ b)]
  exact_mod_cast h

/-- Both integer floors are large enough, uniformly below the target. -/
lemma eventually_cut {d : ℝ} (hd : 1 ≤ d) : ∀ᶠ n : ℝ in atTop, ∀ U : ℝ,
    0 ≤ U → U ≤ n ^ ((4 : ℝ) / 3) →
    2 ≤ n ^ 2 / (100 * d * (n + U)) ∧ 2 ≤ fraction * cutSize n U d ∧
    2 * log n ≤ fraction * cutSize n U d := by
  filter_upwards [eventually_ge_atTop (2 : ℝ), rootLog_tendsto.eventually (eventually_ge_atTop 1),
    eventually_gain (400 * d / fraction) 0] with n hn h1 h U hu hp
  have hd' : 0 < d := by linarith
  have hn' : 0 < n := by linarith
  have ha := fraction_pos
  have hD : 1 ≤ rootLog n ^ 2 := by nlinarith
  have hlog : log n ≤ rootLog n ^ 2 := by
    rw [rootLog_sq (by linarith)]; exact log_le_log hn' (by linarith)
  let x := n ^ 2 / (100 * d * (n + U))
  have hx : 4 * rootLog n ^ 2 < fraction * x := by
    specialize h U hu hp
    rw [zero_mul, exp_zero, mul_one] at h
    unfold x
    field_simp at h ⊢
    linarith
  have hx2 : 2 ≤ x := by
    by_contra! hlt
    linarith [mul_lt_mul_of_pos_left hlt ha, fraction_small]
  have hf : x ≤ 2 * cutSize n U d := by
    change x ≤ 2 * (⌊x⌋₊ : ℝ)
    linarith [Nat.lt_floor_add_one x]
  have hf' := mul_le_mul_of_nonneg_left hf ha.le
  exact ⟨hx2, by linarith, by linarith⟩

lemma eventually_survive {K c : ℝ} (hK : 0 < K) (hc : 0 < c) (a : ℝ) :
    ∀ᶠ n : ℝ in atTop, ∀ U : ℝ, 0 ≤ U → U ≤ n ^ ((4 : ℝ) / 3) →
    K * (n + U) < c * exp (-a * rootLog n) * n ^ 2 := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), rootLog_tendsto.eventually (eventually_ge_atTop 1),
    eventually_gain (K / c) a] with n hn hD h U hu hp
  have hn' : 0 < n := by linarith
  have h' : K / c * exp (a * rootLog n) < n ^ 2 / (n + U) :=
    lt_of_le_of_lt (le_mul_of_one_le_right (by positivity) (by nlinarith : 1 ≤ rootLog n ^ 2))
      (h U hu hp)
  rw [neg_mul, exp_neg]
  field_simp at h' ⊢
  linarith

lemma eventually_scale {d c a : ℝ} (hc : 0 < c) (ha : 0 ≤ a) :
    ∀ᶠ n : ℝ in atTop, 3200 * log 6 * d ^ 2 * exp (-3 * (a + 1) * rootLog n) ≤
      fraction * (c * exp (-a * rootLog n)) := by
  have hf := fraction_pos
  have hl := log_pos (show (1:ℝ) < 6 by norm_num)
  filter_upwards [rootLog_tendsto.eventually
    (eventually_ge_atTop (3200 * log 6 * d ^ 2 / (fraction * c)))] with n h
  have hD : 0 ≤ rootLog n := sqrt_nonneg _
  have h' := (div_le_iff₀ (by positivity : 0 < fraction * c)).mp
    (h.trans (show rootLog n ≤ exp (rootLog n) by linarith [add_one_le_exp (rootLog n)]))
  calc
    _ ≤ exp (rootLog n) * (fraction * c) * exp (-3 * (a + 1) * rootLog n) := by gcongr
    _ = fraction * (c * exp (rootLog n + -3 * (a + 1) * rootLog n)) := by rw [exp_add]; ring
    _ ≤ _ := by gcongr; nlinarith

end
end WiredThresholds
