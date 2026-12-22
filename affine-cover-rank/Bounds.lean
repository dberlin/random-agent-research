import Mathlib

/-!
# Numerical lemmas: the absorption inequality and the final arithmetic of Theorems 1–3

* `logb_two_add_le`: `log₂(2 + x) ≤ 2 + x/2` for `x ≥ 0`.
* `absorb`: if `x ≤ A (P + log₂(2 + x))` with `x ≥ 0`, `A ≥ 1`, then `x ≤ 2A(P + log₂ A + 2)`
  (inequality (3.1) of the paper).
* `count_input`, `count_arith`, `count_bound`: the arithmetic turning the weighted power bound
  (Theorem 7) and the local charge (Lemma 9) into `log₂ k ≤ M_δ log₂²(2s) log₂(2sr)`.
* `binom_sum_le`, `codim_choice`, `codim_arith`: the parameter choice and final arithmetic for
  bounded codimension.
* `coordinate_arith`, `coordinate_poly`: the final arithmetic for coordinate pieces.
-/

namespace AffineCoverRank

open Real Finset

lemma two_rpow_two : (2 : ℝ) ^ (2 : ℝ) = 4 := by
  rw [Real.rpow_two]; norm_num

/-- `log₂(2 + x) ≤ 2 + x/2` for `x ≥ 0`. -/
lemma logb_two_add_le {x : ℝ} (hx : 0 ≤ x) : logb 2 (2 + x) ≤ 2 + x / 2 := by
  rw [logb_le_iff_le_rpow (by norm_num) (by linarith)]
  have h1 : (2 : ℝ) ^ (2 + x / 2) = 4 * exp (log 2 * (x / 2)) := by
    rw [rpow_add (by norm_num), rpow_def_of_pos (by norm_num) (x / 2), two_rpow_two]
  have h2 := add_one_le_exp (log 2 * (x / 2))
  have h3 := log_two_gt_d9
  rw [h1]
  nlinarith

/-- `log₂ y ≤ y` for `y ≥ 1`. -/
lemma logb_le_self {y : ℝ} (hy : 1 ≤ y) : logb 2 y ≤ y := by
  rcases le_or_gt 2 y with h | h
  · have := logb_two_add_le (show 0 ≤ y - 2 by linarith)
    rw [show 2 + (y - 2) = y by ring] at this
    linarith
  · have : logb 2 y ≤ logb 2 2 := logb_le_logb_of_le (by norm_num) (by linarith) h.le
    rw [logb_self_eq_one (by norm_num)] at this
    linarith

/-- **Absorption, inequality (3.1).** If `x ≤ A (P + log₂(2 + x))` with `x ≥ 0` and `A ≥ 1`,
then `x ≤ 2 A (P + log₂ A + 2)`. -/
theorem absorb {x A P : ℝ} (hx : 0 ≤ x) (hA : 1 ≤ A)
    (h : x ≤ A * (P + logb 2 (2 + x))) : x ≤ 2 * A * (P + logb 2 A + 2) := by
  have hApos : 0 < A := by linarith
  have h1 : logb 2 (2 + x) ≤ logb 2 A + logb 2 (2 + x / A) := by
    rw [← logb_mul hApos.ne' (by positivity)]
    apply logb_le_logb_of_le (by norm_num) (by linarith)
    rw [mul_add, mul_div_cancel₀ _ hApos.ne']
    nlinarith
  have h2 := logb_two_add_le (div_nonneg hx hApos.le)
  have h4 : A * logb 2 (2 + x) ≤ A * (logb 2 A + 2) + x / 2 := by
    have h12 : logb 2 (2 + x) ≤ logb 2 A + (2 + x / A / 2) := by linarith
    have := mul_le_mul_of_nonneg_left h12 hApos.le
    have e : A * (logb 2 A + (2 + x / A / 2)) = A * (logb 2 A + 2) + x / 2 := by
      field_simp; ring
    linarith
  nlinarith

/-! ## Arbitrary affine pieces: the count bound -/

/-- `A_δ = (18 + 5 log₂(1/δ)) · 24 ln(4/δ) / δ`. -/
noncomputable def Aδ (δ : ℝ) : ℝ := (18 + 5 * logb 2 (1 / δ)) * 24 * log (4 / δ) / δ

/-- `U_δ = A_δ (3 + log₂(1/δ))²`. -/
noncomputable def Uδ (δ : ℝ) : ℝ := Aδ δ * (3 + logb 2 (1 / δ)) ^ 2

/-- `M_δ = 2 U_δ (5 + log₂ U_δ)`. -/
noncomputable def Mδ (δ : ℝ) : ℝ := 2 * Uδ δ * (5 + logb 2 (Uδ δ))

lemma logb_inv_nonneg {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) : 0 ≤ logb 2 (1 / δ) :=
  logb_nonneg (by norm_num) (by rw [le_div_iff₀ h0]; linarith)

lemma one_le_log_four_div {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) : 1 ≤ log (4 / δ) := by
  have h4 : (4 : ℝ) ≤ 4 / δ := by rw [le_div_iff₀ h0]; linarith
  have : log 4 ≤ log (4 / δ) := log_le_log (by norm_num) h4
  have h2 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
  have := log_two_gt_d9
  linarith

lemma one_le_Aδ {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) : 1 ≤ Aδ δ := by
  have hd := logb_inv_nonneg h0 h1
  have hl := one_le_log_four_div h0 h1
  unfold Aδ
  rw [le_div_iff₀ h0]
  have : 18 * 24 * 1 ≤ (18 + 5 * logb 2 (1 / δ)) * 24 * log (4 / δ) := by
    have := mul_le_mul (show (18 : ℝ) * 24 ≤ (18 + 5 * logb 2 (1 / δ)) * 24 by nlinarith) hl
      (by norm_num) (by nlinarith)
    linarith
  nlinarith

lemma one_le_Uδ {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) : 1 ≤ Uδ δ := by
  have hd := logb_inv_nonneg h0 h1
  have hA := one_le_Aδ h0 h1
  unfold Uδ
  have : (1 : ℝ) ≤ (3 + logb 2 (1 / δ)) ^ 2 := by nlinarith
  nlinarith

/-- From the raw output of the weighted power bound to a closed form: with `γ = δ/2`,
`q ≤ ⌈(m + 1)/γ⌉`, `m ≤ L + 2` and local sparsities at most `64 s² r / δ³`,
`8 q (1 + 2^(w+1) m) R ≤ 2^13 2^w (L + 2)² s² r / δ⁴`. -/
theorem count_input {δ s r L w R : ℝ} {q m : ℕ} (h0 : 0 < δ) (h1 : δ ≤ 1) (_hs : 0 ≤ s)
    (_hr : 0 ≤ r) (hL : 0 ≤ L) (hw : 0 ≤ w) (hm : (m : ℝ) ≤ L + 2)
    (hq : q ≤ ⌈((m : ℝ) + 1) / (δ / 2)⌉₊) (hR0 : 0 ≤ R) (hR : R ≤ 64 * s ^ 2 * r / δ ^ 3) :
    8 * q * (1 + 2 ^ (w + 1) * m) * R ≤ 2 ^ 13 * 2 ^ w * (L + 2) ^ 2 * s ^ 2 * r / δ ^ 4 := by
  have hq' : (q : ℝ) ≤ 4 * (L + 2) / δ := by
    have hc : (q : ℝ) ≤ ((m : ℝ) + 1) / (δ / 2) + 1 := by
      have := Nat.ceil_lt_add_one (show 0 ≤ ((m : ℝ) + 1) / (δ / 2) by positivity)
      have : (q : ℝ) ≤ ⌈((m : ℝ) + 1) / (δ / 2)⌉₊ := by exact_mod_cast hq
      linarith
    have e : ((m : ℝ) + 1) / (δ / 2) = 2 * (m + 1) / δ := by field_simp
    rw [e] at hc
    have : 2 * ((m : ℝ) + 1) / δ + 1 ≤ 4 * (L + 2) / δ := by
      rw [div_add_one h0.ne', div_le_div_iff_of_pos_right h0]
      linarith
    linarith
  have h2w : (2 : ℝ) ≤ 2 ^ (w + 1) := by
    have : (2 : ℝ) ^ (1 : ℝ) ≤ 2 ^ (w + 1) := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    simpa using this
  have hpw : (2 : ℝ) ^ (w + 1) = 2 * 2 ^ w := by
    rw [rpow_add (by norm_num), rpow_one]; ring
  have hfac : 1 + 2 ^ (w + 1) * (m : ℝ) ≤ 4 * 2 ^ w * (L + 2) := by
    have : 1 ≤ 2 ^ (w + 1) * (L + 2) := by nlinarith
    have : 2 ^ (w + 1) * (m : ℝ) ≤ 2 ^ (w + 1) * (L + 2) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    rw [hpw] at *
    nlinarith
  have hpos : (0 : ℝ) ≤ 2 ^ w := by positivity
  calc 8 * q * (1 + 2 ^ (w + 1) * m) * R
      ≤ 8 * (4 * (L + 2) / δ) * (4 * 2 ^ w * (L + 2)) * (64 * s ^ 2 * r / δ ^ 3) := by
        gcongr
    _ = 2 ^ 13 * 2 ^ w * (L + 2) ^ 2 * s ^ 2 * r / δ ^ 4 := by
        field_simp; ring

/-- **Arithmetic of Theorem 1.** If `2^(η L) ≤ 2^13 2^w (L+2)² s² r / δ⁴` with
`η = δ / (24 w² ln(4/δ))`, `1 ≤ w ≤ 3 + log₂ s + log₂(1/δ)`, then
`L ≤ M_δ log₂²(2s) log₂(2sr)`. -/
theorem count_arith {δ s r L w : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) (hs : 1 ≤ s) (hr : 1 ≤ r)
    (hL : 0 ≤ L) (hw1 : 1 ≤ w) (hw : w ≤ 3 + logb 2 s + logb 2 (1 / δ))
    (hB : (2 : ℝ) ^ (δ / (24 * w ^ 2 * log (4 / δ)) * L) ≤
      2 ^ 13 * 2 ^ w * (L + 2) ^ 2 * s ^ 2 * r / δ ^ 4) :
    L ≤ Mδ δ * logb 2 (2 * s) ^ 2 * logb 2 (2 * s * r) := by
  set d := logb 2 (1 / δ) with hd_def
  have hd : 0 ≤ d := logb_inv_nonneg h0 h1
  have hls : 0 ≤ logb 2 s := logb_nonneg (by norm_num) hs
  have hlr : 0 ≤ logb 2 r := logb_nonneg (by norm_num) hr
  have hspos : 0 < s := by linarith
  have hrpos : 0 < r := by linarith
  set P := logb 2 (2 * s * r) with hP_def
  have hP : P = 1 + logb 2 s + logb 2 r := by
    rw [hP_def, logb_mul (by positivity) hrpos.ne', logb_mul (by norm_num) hspos.ne',
      logb_self_eq_one (by norm_num)]
  have hlogL : 1 ≤ logb 2 (2 + L) := by
    rw [le_logb_iff_rpow_le (by norm_num) (by linarith)]; simp; linarith
  have hlog4 := one_le_log_four_div h0 h1
  -- take logarithms of hB
  have hdδ : logb 2 δ = -d := by
    rw [hd_def, one_div, logb_inv]; ring
  have hlogRHS : logb 2 (2 ^ 13 * 2 ^ w * (L + 2) ^ 2 * s ^ 2 * r / δ ^ 4) =
      13 + w + 2 * logb 2 (2 + L) + 2 * logb 2 s + logb 2 r + 4 * d := by
    have hL2 : (0 : ℝ) < L + 2 := by linarith
    rw [logb_div (by positivity) (by positivity), logb_mul (by positivity) hrpos.ne',
      logb_mul (by positivity) (by positivity), logb_mul (by positivity) (by positivity),
      logb_mul (by positivity) (by positivity), logb_pow, logb_pow, logb_pow,
      logb_rpow (by norm_num) (by norm_num), logb_pow, logb_self_eq_one (by norm_num), hdδ,
      add_comm L 2]
    push_cast; ring
  set η := δ / (24 * w ^ 2 * log (4 / δ)) with hη
  have hηpos : 0 < η := by positivity
  have hmain : η * L ≤ 13 + w + 2 * logb 2 (2 + L) + 2 * logb 2 s + logb 2 r + 4 * d := by
    have := logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hB
    rwa [logb_rpow (by norm_num) (by norm_num), hlogRHS] at this
  have hstuff : 13 + w + 2 * logb 2 (2 + L) + 2 * logb 2 s + logb 2 r + 4 * d ≤
      (18 + 5 * d) * (P + logb 2 (2 + L)) := by
    rw [hP]; nlinarith
  set A := Aδ δ * w ^ 2 with hA_def
  have hAeq : A = (18 + 5 * d) / η := by
    rw [hA_def, hη, Aδ, ← hd_def]; field_simp
  have hA1 : 1 ≤ A := by
    have := one_le_Aδ h0 h1
    have : (1 : ℝ) ≤ w ^ 2 := by nlinarith
    nlinarith
  have hLA : L ≤ A * (P + logb 2 (2 + L)) := by
    rw [hAeq, div_mul_eq_mul_div, le_div_iff₀ hηpos]
    nlinarith
  have hab := absorb hL hA1 hLA
  -- replace `A` by `U_δ ℓ²`
  set ℓ := logb 2 (2 * s) with hℓ_def
  have hℓ : ℓ = 1 + logb 2 s := by
    rw [hℓ_def, logb_mul (by norm_num) hspos.ne', logb_self_eq_one (by norm_num)]
  have hℓ1 : 1 ≤ ℓ := by rw [hℓ]; linarith
  have hℓP : ℓ ≤ P := by rw [hℓ, hP]; linarith
  have hwℓ : w ≤ (3 + d) * ℓ := by rw [hℓ]; nlinarith
  have hU1 := one_le_Uδ h0 h1
  have hAU : A ≤ Uδ δ * ℓ ^ 2 := by
    rw [hA_def, Uδ]
    have hA0 : 0 ≤ Aδ δ := by linarith [one_le_Aδ h0 h1]
    have : w ^ 2 ≤ ((3 + d) * ℓ) ^ 2 := pow_le_pow_left₀ (by linarith) hwℓ 2
    calc Aδ δ * w ^ 2 ≤ Aδ δ * ((3 + d) * ℓ) ^ 2 := mul_le_mul_of_nonneg_left this hA0
      _ = Aδ δ * (3 + d) ^ 2 * ℓ ^ 2 := by ring
  have hlogA : logb 2 A ≤ logb 2 (Uδ δ) + 2 * P := by
    have h1' : logb 2 A ≤ logb 2 (Uδ δ * ℓ ^ 2) :=
      logb_le_logb_of_le (by norm_num) (by linarith) hAU
    have e : logb 2 (Uδ δ * ℓ ^ 2) = logb 2 (Uδ δ) + 2 * logb 2 ℓ := by
      rw [logb_mul (ne_of_gt (by linarith)) (pow_pos (by linarith) 2).ne', logb_pow]
      push_cast; ring
    have := logb_le_self hℓ1
    linarith
  have hlogA0 : 0 ≤ logb 2 A := logb_nonneg (by norm_num) hA1
  have hlogU0 : 0 ≤ logb 2 (Uδ δ) := logb_nonneg (by norm_num) hU1
  have hP1 : 1 ≤ P := by rw [hP]; linarith
  calc L ≤ 2 * A * (P + logb 2 A + 2) := hab
    _ ≤ 2 * (Uδ δ * ℓ ^ 2) * (P + (logb 2 (Uδ δ) + 2 * P) + 2) := by
        gcongr
    _ ≤ 2 * (Uδ δ * ℓ ^ 2) * (P * (5 + logb 2 (Uδ δ))) := by
        gcongr
        nlinarith
    _ = Mδ δ * ℓ ^ 2 * P := by rw [Mδ]; ring

/-- **Theorem 1, arithmetic part, from the raw inputs.** With `w = ⌈log₂(4s/δ)⌉`,
`m = ⌈L⌉ + 1`, `q ≤ ⌈(m+1)/γ⌉`, `γ = δ/2`, local sparsities `R ≤ 64 s² r/δ³`, and the weighted
power bound `2^(η L) ≤ 8 q (1 + 2^(w+1) m) R` with `η = γ/(12 w² ln(2/γ))`, one has
`L ≤ M_δ log₂²(2s) log₂(2sr)`. -/
theorem count_bound {δ s r L R : ℝ} {q : ℕ} (h0 : 0 < δ) (h1 : δ ≤ 1) (hs : 1 ≤ s)
    (hr : 1 ≤ r) (hL : 0 ≤ L)
    (hq : q ≤ ⌈(((⌈L⌉₊ + 1 : ℕ) : ℝ) + 1) / (δ / 2)⌉₊) (hR0 : 0 ≤ R)
    (hR : R ≤ 64 * s ^ 2 * r / δ ^ 3)
    (hB : (2 : ℝ) ^ ((δ / 2) / (12 * (⌈logb 2 (4 * s / δ)⌉₊ : ℝ) ^ 2 * log (2 / (δ / 2))) * L) ≤
      8 * q * (1 + 2 ^ ((⌈logb 2 (4 * s / δ)⌉₊ : ℝ) + 1) * ((⌈L⌉₊ + 1 : ℕ) : ℝ)) * R) :
    L ≤ Mδ δ * logb 2 (2 * s) ^ 2 * logb 2 (2 * s * r) := by
  set w : ℝ := (⌈logb 2 (4 * s / δ)⌉₊ : ℝ) with hw_def
  have hspos : 0 < s := by linarith
  have hx : logb 2 (4 * s / δ) = 2 + logb 2 s + logb 2 (1 / δ) := by
    rw [show 4 * s / δ = 4 * (s * (1 / δ)) by ring, logb_mul (by norm_num) (by positivity),
      logb_mul hspos.ne' (by positivity), show (4 : ℝ) = 2 ^ (2 : ℝ) by rw [two_rpow_two],
      logb_rpow (by norm_num) (by norm_num)]
    ring
  have hd := logb_inv_nonneg h0 h1
  have hls : 0 ≤ logb 2 s := logb_nonneg (by norm_num) hs
  have hw1 : 1 ≤ w := by
    have : logb 2 (4 * s / δ) ≤ w := Nat.le_ceil _
    linarith
  have hw2 : w ≤ 3 + logb 2 s + logb 2 (1 / δ) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ logb 2 (4 * s / δ) by linarith)
    linarith
  have hm : (((⌈L⌉₊ + 1 : ℕ) : ℝ)) ≤ L + 2 := by
    have := Nat.ceil_lt_add_one hL
    push_cast; linarith
  have hin := count_input (w := w) h0 h1 hspos.le (by linarith) hL (by linarith) hm hq hR0 hR
  have hη : (δ / 2) / (12 * w ^ 2 * log (2 / (δ / 2))) = δ / (24 * w ^ 2 * log (4 / δ)) := by
    rw [show 2 / (δ / 2) = 4 / δ by field_simp; ring]; field_simp; ring
  rw [hη] at hB
  exact count_arith h0 h1 hs hr hL hw1 hw2 (hB.trans hin)

/-! ## Bounded codimension -/

/-- `∑_{j ≤ c} C(l, j) ≤ 2^c (3/2)^l`. -/
theorem binom_sum_le (l c : ℕ) :
    (∑ j ∈ range (c + 1), (l.choose j : ℝ)) ≤ 2 ^ c * (3 / 2) ^ l := by
  have hpow : ((3 : ℝ) / 2) ^ l = ∑ j ∈ range (l + 1), (1 / 2 : ℝ) ^ j * (l.choose j) := by
    rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, add_pow]
    simp
  have hstep : ∀ j ∈ range (c + 1), (l.choose j : ℝ) ≤ 2 ^ c * ((1 / 2 : ℝ) ^ j * l.choose j) := by
    intro j hj
    have hjc : j ≤ c := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have : (2 : ℝ) ^ c * (1 / 2) ^ j = 2 ^ (c - j) := by
      rw [one_div, inv_pow, ← div_eq_mul_inv]
      exact (pow_sub₀ _ (by norm_num) hjc).symm
    have h1 : (1 : ℝ) ≤ 2 ^ (c - j) := one_le_pow₀ (by norm_num)
    calc (l.choose j : ℝ) ≤ 2 ^ (c - j) * l.choose j := le_mul_of_one_le_left (by positivity) h1
      _ = 2 ^ c * ((1 / 2 : ℝ) ^ j * l.choose j) := by rw [← this]; ring
  calc (∑ j ∈ range (c + 1), (l.choose j : ℝ))
      ≤ ∑ j ∈ range (c + 1), 2 ^ c * ((1 / 2 : ℝ) ^ j * l.choose j) := sum_le_sum hstep
    _ = 2 ^ c * ∑ j ∈ range (c + 1), (1 / 2 : ℝ) ^ j * l.choose j := by rw [mul_sum]
    _ ≤ 2 ^ c * ∑ j ∈ range (l + 1), (1 / 2 : ℝ) ^ j * l.choose j := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc ∑ j ∈ range (c + 1), (1 / 2 : ℝ) ^ j * l.choose j
            ≤ ∑ j ∈ range (c + 1 + (l + 1)), (1 / 2 : ℝ) ^ j * l.choose j :=
              sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => by positivity)
          _ = ∑ j ∈ range (l + 1), (1 / 2 : ℝ) ^ j * l.choose j := by
              refine (sum_subset (range_mono (by omega)) (fun j _ hj => ?_)).symm
              have : l < j := by simp at hj; omega
              simp [Nat.choose_eq_zero_of_lt this]
    _ = 2 ^ c * (3 / 2) ^ l := by rw [hpow]

/-- **Parameter choice for bounded codimension.** With `d = log₂(1/δ)` and
`l = ⌈3 (c + 2 + d)⌉`, the small owners have total mass at most `2 ∑_{j ≤ c} C(l,j) / 2^l ≤ δ/2`. -/
theorem codim_choice {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) (c : ℕ) :
    2 * (∑ j ∈ range (c + 1), ((⌈3 * (c + 2 + logb 2 (1 / δ))⌉₊).choose j : ℝ)) /
      2 ^ ⌈3 * (c + 2 + logb 2 (1 / δ))⌉₊ ≤ δ / 2 := by
  set d := logb 2 (1 / δ)
  have hd := logb_inv_nonneg h0 h1
  set l := ⌈3 * (c + 2 + d)⌉₊
  have hl : 3 * (c + 2 + d) ≤ (l : ℝ) := Nat.le_ceil _
  have hB := binom_sum_le l c
  have h34 : ((3 : ℝ) / 4) ^ l ≤ (2 : ℝ) ^ (-(l : ℝ) / 3) := by
    have e1 : ((3 : ℝ) / 4) ^ l = (((3 : ℝ) / 4) ^ (3 : ℝ)) ^ ((l : ℝ) / 3) := by
      rw [← rpow_mul (by norm_num), show (3 : ℝ) * (l / 3) = l by ring, rpow_natCast]
    have e2 : (2 : ℝ) ^ (-(l : ℝ) / 3) = ((1 : ℝ) / 2) ^ ((l : ℝ) / 3) := by
      rw [show -(l : ℝ) / 3 = -((l : ℝ) / 3) by ring, rpow_neg (by norm_num),
        div_rpow (by norm_num) (by norm_num), one_rpow, one_div]
    rw [e1, e2]
    apply rpow_le_rpow (by positivity) _ (by positivity)
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]; norm_num
  have hδ : (2 : ℝ) ^ (-d) = δ := by
    rw [rpow_neg (by norm_num), rpow_logb (by norm_num) (by norm_num) (by positivity)]
    simp
  have key : 2 * (2 ^ c * (3 / 2) ^ l) / 2 ^ l ≤ δ / 2 := by
    have e : 2 * ((2 : ℝ) ^ c * (3 / 2) ^ l) / 2 ^ l = 2 ^ ((c : ℝ) + 1) * (3 / 4) ^ l := by
      rw [rpow_add (by norm_num), rpow_one, rpow_natCast, div_pow, div_pow,
        show (4 : ℝ) ^ l = 2 ^ l * 2 ^ l by rw [← mul_pow]; norm_num]
      field_simp
    rw [e]
    calc (2 : ℝ) ^ ((c : ℝ) + 1) * (3 / 4) ^ l ≤ 2 ^ ((c : ℝ) + 1) * 2 ^ (-(l : ℝ) / 3) := by
          gcongr
      _ = 2 ^ ((c : ℝ) + 1 + (-(l : ℝ) / 3)) := by rw [← rpow_add (by norm_num)]
      _ ≤ 2 ^ (-1 + -d) := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = δ / 2 := by
          rw [rpow_add (by norm_num), hδ, rpow_neg_one]; ring
  calc 2 * (∑ j ∈ range (c + 1), (l.choose j : ℝ)) / 2 ^ l
      ≤ 2 * (2 ^ c * (3 / 2) ^ l) / 2 ^ l := by gcongr
    _ ≤ δ / 2 := key

/-- **Arithmetic of Theorem 2.** If, after keeping `s' ≤ 2^l` pieces (floor `δ/2`, rank
`r' ≤ r`), Theorem 1 gives `L ≤ M log₂²(2s') log₂(2s'r')`, then with
`l = ⌈3(c + 2 + log₂(1/δ))⌉`, `L ≤ M (8 + 3 log₂(1/δ))³ (1+c)² (1 + c + log₂ r)`. -/
theorem codim_arith {δ M L s' r' r : ℝ} (c : ℕ) (h0 : 0 < δ) (h1 : δ ≤ 1) (hM : 0 ≤ M)
    (hs1 : 1 ≤ s') (hs2 : s' ≤ 2 ^ ⌈3 * (c + 2 + logb 2 (1 / δ))⌉₊) (hr1 : 1 ≤ r')
    (hr2 : r' ≤ r)
    (hL : L ≤ M * logb 2 (2 * s') ^ 2 * logb 2 (2 * s' * r')) :
    L ≤ M * (8 + 3 * logb 2 (1 / δ)) ^ 3 * (1 + c) ^ 2 * (1 + c + logb 2 r) := by
  set d := logb 2 (1 / δ)
  have hd := logb_inv_nonneg h0 h1
  set l := ⌈3 * (c + 2 + d)⌉₊
  have hl : (l : ℝ) < 3 * (c + 2 + d) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hsp : 0 < s' := by linarith
  have hrp : 0 < r' := by linarith
  have hls : logb 2 s' ≤ l := by
    have := logb_le_logb_of_le (b := 2) (by norm_num) hsp hs2
    rwa [← rpow_natCast, logb_rpow (by norm_num) (by norm_num)] at this
  have hls0 : 0 ≤ logb 2 s' := logb_nonneg (by norm_num) hs1
  have hlr : logb 2 r' ≤ logb 2 r := logb_le_logb_of_le (by norm_num) hrp hr2
  have hlr0 : 0 ≤ logb 2 r' := logb_nonneg (by norm_num) hr1
  have e1 : logb 2 (2 * s') = 1 + logb 2 s' := by
    rw [logb_mul (by norm_num) hsp.ne', logb_self_eq_one (by norm_num)]
  have e2 : logb 2 (2 * s' * r') = 1 + logb 2 s' + logb 2 r' := by
    rw [logb_mul (by positivity) hrp.ne', e1]
  rw [e1, e2] at hL
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hlb : 1 + (l : ℝ) ≤ (8 + 3 * d) * (1 + c) := by nlinarith
  have hK : 1 ≤ 8 + 3 * d := by linarith
  calc L ≤ M * (1 + logb 2 s') ^ 2 * (1 + logb 2 s' + logb 2 r') := hL
    _ ≤ M * (1 + l) ^ 2 * (1 + l + logb 2 r) := by gcongr
    _ ≤ M * ((8 + 3 * d) * (1 + c)) ^ 2 * ((8 + 3 * d) * (1 + c) + logb 2 r) := by
        have : 0 ≤ logb 2 r := hlr0.trans hlr
        gcongr
    _ ≤ M * ((8 + 3 * d) * (1 + c)) ^ 2 * ((8 + 3 * d) * (1 + c + logb 2 r)) := by
        have : 0 ≤ logb 2 r := hlr0.trans hlr
        gcongr
        nlinarith
    _ = M * (8 + 3 * d) ^ 3 * (1 + c) ^ 2 * (1 + c + logb 2 r) := by ring

/-! ## Coordinate pieces -/

lemma logb_three_bounds : 3 / 2 ≤ logb 2 3 ∧ logb 2 3 ≤ 8 / 5 := by
  constructor
  · rw [le_logb_iff_rpow_le (by norm_num) (by norm_num)]
    have : (2 : ℝ) ^ ((3 : ℝ) / 2) = 2 * sqrt 2 := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, rpow_add (by norm_num), rpow_one,
        ← sqrt_eq_rpow]
    rw [this]
    have h := sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [sqrt_nonneg 2]
  · rw [logb_le_iff_le_rpow (by norm_num) (by norm_num)]
    -- 3^5 = 243 ≤ 256 = 2^8
    have h : (3 : ℝ) ^ (5 : ℕ) ≤ ((2 : ℝ) ^ ((8 : ℝ) / 5)) ^ (5 : ℕ) := by
      rw [← rpow_natCast ((2 : ℝ) ^ ((8 : ℝ) / 5)), ← rpow_mul (by norm_num)]; norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h

/-- **Arithmetic of Theorem 3.** With `D = max(1, s/R)`, `L* = ⌈2 log₂(3BD)⌉ + 6`, `R ≥ 1`,
`B ≥ 1`, `0 < δ ≤ 1`: if `X ≤ (s/D)(2L* + 8) + 2L*/δ + R(1 + 4L*/δ)` then
`X ≤ 81 δ⁻¹ R log₂(2 + BD)`. -/
theorem coordinate_arith {δ R s B X : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) (hR : 1 ≤ R) (hs : 0 ≤ s)
    (hB : 1 ≤ B)
    (hX : X ≤ s / max 1 (s / R) * (2 * (⌈2 * logb 2 (3 * B * max 1 (s / R))⌉₊ + 6) + 8) +
      2 * (⌈2 * logb 2 (3 * B * max 1 (s / R))⌉₊ + 6) / δ +
      R * (1 + 4 * (⌈2 * logb 2 (3 * B * max 1 (s / R))⌉₊ + 6) / δ)) :
    X ≤ 81 / δ * R * logb 2 (2 + B * max 1 (s / R)) := by
  set D := max 1 (s / R) with hD
  have hD1 : 1 ≤ D := le_max_left _ _
  have hsD : s / D ≤ R := by
    rw [div_le_iff₀ (by linarith)]
    have : s / R ≤ D := le_max_right _ _
    rw [div_le_iff₀ (by linarith)] at this
    linarith
  have hsD0 : 0 ≤ s / D := div_nonneg hs (by linarith)
  have hBD : 1 ≤ B * D := by nlinarith
  set Ls := (⌈2 * logb 2 (3 * B * D)⌉₊ : ℝ) + 6 with hLs
  have hlog3BD : logb 2 (3 * B * D) = logb 2 3 + logb 2 (B * D) := by
    rw [mul_assoc, logb_mul (by norm_num) (by positivity)]
  have hlBD : logb 2 (B * D) ≤ logb 2 (2 + B * D) :=
    logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  have hl2BD : logb 2 3 ≤ logb 2 (2 + B * D) :=
    logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
  have h3 := logb_three_bounds
  have hLs0 : 0 ≤ Ls := by positivity
  have hLsle : Ls ≤ 9 * logb 2 (2 + B * D) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 2 * logb 2 (3 * B * D) by
      rw [hlog3BD]; have := logb_nonneg (b := 2) (by norm_num) hBD; linarith)
    rw [hLs]
    have : logb 2 (B * D) ≥ 0 := logb_nonneg (by norm_num) hBD
    nlinarith
  have hstep : X ≤ R / δ * (8 * Ls + 9) := by
    have e1 : s / D * (2 * Ls + 8) ≤ R / δ * (2 * Ls + 8) := by
      have : R ≤ R / δ := by rw [le_div_iff₀ h0]; nlinarith
      have := mul_le_mul_of_nonneg_right (hsD.trans this) (show 0 ≤ 2 * Ls + 8 by linarith)
      linarith
    have e2 : 2 * Ls / δ ≤ R / δ * (2 * Ls) := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right h0]; nlinarith
    have e3 : R * (1 + 4 * Ls / δ) ≤ R / δ * (1 + 4 * Ls) := by
      have hRδ : R ≤ R / δ := by rw [le_div_iff₀ h0]; nlinarith
      calc R * (1 + 4 * Ls / δ) = R + R * (4 * Ls) / δ := by ring
        _ ≤ R / δ + R * (4 * Ls) / δ := by linarith
        _ = R / δ * (1 + 4 * Ls) := by ring
    have : X ≤ R / δ * (2 * Ls + 8) + R / δ * (2 * Ls) + R / δ * (1 + 4 * Ls) := by
      linarith
    linarith
  have hRδ : 0 ≤ R / δ := by positivity
  have hlog1 : 1 ≤ logb 2 (2 + B * D) := by linarith
  calc X ≤ R / δ * (8 * Ls + 9) := hstep
    _ ≤ R / δ * (81 * logb 2 (2 + B * D)) := by gcongr; nlinarith
    _ = 81 / δ * R * logb 2 (2 + B * D) := by ring

/-- **Polynomial consequence of Theorem 3.** If `s ≤ H log₂ k` and
`log₂ k ≤ 81 δ⁻¹ R log₂(2 + B max(1, s/R))`, then `log₂ k / R ≤ 2A(P + log₂ A + 2)` with
`A = 81/δ` and `P = log₂(2 + B max(1, H))`. -/
theorem coordinate_poly {δ R s B H K : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) (hR : 1 ≤ R) (hB : 1 ≤ B)
    (hH : 0 < H) (hK : 0 ≤ K) (_hs0 : 0 ≤ s) (hs : s ≤ H * K)
    (hk : K ≤ 81 / δ * R * logb 2 (2 + B * max 1 (s / R))) :
    K / R ≤ 2 * (81 / δ) * (logb 2 (2 + B * max 1 H) + logb 2 (81 / δ) + 2) := by
  set z := K / R with hz
  have hRpos : 0 < R := by linarith
  have hz0 : 0 ≤ z := div_nonneg hK hRpos.le
  have hA1 : 1 ≤ 81 / δ := by rw [le_div_iff₀ h0]; linarith
  set B' := B * max 1 H
  have hB'1 : 1 ≤ B' := by
    have : (1 : ℝ) ≤ max 1 H := le_max_left _ _
    nlinarith
  have hmax : B * max 1 (s / R) ≤ B' * (2 + z) := by
    have hsR : s / R ≤ H * z := by
      rw [hz, div_le_iff₀ hRpos]; field_simp; nlinarith
    have : max 1 (s / R) ≤ max 1 H * (2 + z) := by
      apply max_le
      · have : (1 : ℝ) ≤ max 1 H := le_max_left _ _
        nlinarith
      · have : H ≤ max 1 H := le_max_right _ _
        nlinarith
    calc B * max 1 (s / R) ≤ B * (max 1 H * (2 + z)) := by gcongr
      _ = B' * (2 + z) := by ring
  have hprod : 2 + B * max 1 (s / R) ≤ (2 + B') * (2 + z) := by nlinarith
  have hlog : logb 2 (2 + B * max 1 (s / R)) ≤ logb 2 (2 + B') + logb 2 (2 + z) := by
    rw [← logb_mul (by positivity) (by positivity)]
    exact logb_le_logb_of_le (by norm_num) (by positivity) hprod
  have hzle : z ≤ 81 / δ * (logb 2 (2 + B') + logb 2 (2 + z)) := by
    rw [hz, div_le_iff₀ hRpos]
    calc K ≤ 81 / δ * R * logb 2 (2 + B * max 1 (s / R)) := hk
      _ ≤ 81 / δ * R * (logb 2 (2 + B') + logb 2 (2 + z)) := by
          gcongr
      _ = 81 / δ * (logb 2 (2 + B') + logb 2 (2 + z)) * R := by ring
  exact absorb hz0 hA1 hzle

end AffineCoverRank
