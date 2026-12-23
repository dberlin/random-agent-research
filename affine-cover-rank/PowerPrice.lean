import MereCover

/-! Converting intrinsic gluing at price eight into the weighted exponent.
The only use of the test law here is the missing fraction of a nonconstant mask. -/
namespace AffineCoverRank.Flats
open Real
noncomputable section

variable {w : ℕ} {γ : ℝ}

private lemma price_factors (hw : 1 ≤ w) (hg : 0 < γ) (h1 : γ ≤ 1)
    (miss : γ * 2^w + 1 ≤ 2^w) :
    let D := 12 * (w : ℝ)^2 * log (2/γ)
    γ*(28*w + 1) ≤ D ∧ γ*(56*(w:ℝ)^2 + 113*w + 4) ≤ D*(w + 7) := by
  intro D
  have hlog : 69/100 + (1-γ) ≤ log (2/γ) := by
    rw [log_div (by norm_num) hg.ne']
    linarith [log_two_gt_d9,log_le_sub_one_of_pos hg]
  unfold D
  by_cases h : 4 ≤ w
  · have h4 : 4 ≤ (w:ℝ) := by exact_mod_cast h
    have lo : 8*(w:ℝ)^2 ≤ 12*(w:ℝ)^2*log (2/γ) := by
      nlinarith only [mul_le_mul_of_nonneg_left (show 2/3 ≤ log (2/γ) by linarith)
        (sq_nonneg (w:ℝ))]
    constructor
    · refine le_trans (mul_le_of_le_one_left (by positivity) h1) (le_trans ?_ lo)
      nlinarith
    · refine le_trans (mul_le_of_le_one_left (by positivity) h1)
        (le_trans ?_ (mul_le_mul_of_nonneg_right lo (by positivity)))
      have sq : 16 ≤ (w:ℝ)^2 := by nlinarith
      linarith only [h4,mul_le_mul_of_nonneg_right sq (Nat.cast_nonneg (α := ℝ) w)]
  have lim : w ≤ 3 := by omega
  interval_cases w
  · norm_num at miss ⊢
    have h4 := log_le_log (by norm_num : (0:ℝ) < 2^2)
      (show (2:ℝ)^2 ≤ 2/γ by rw [le_div_iff₀ hg]; linarith)
    rw [log_pow] at h4
    push_cast at h4
    constructor <;> linarith [log_two_gt_d9]
  · norm_num at miss ⊢; constructor <;> linarith
  · norm_num at miss ⊢; constructor <;> linarith

/-- Price eight suffices for the published exponent without the cover-count
factor. A constant-one mask is covered by the first branch of `source`. -/
theorem power_price {K M : ℝ} (hw : 1 ≤ w) (hg : 0 < γ) (h1 : γ ≤ 1)
    (hk : 1 ≤ K) (hm : 1 ≤ M)
    (source : K ≤ M ∨ (γ * 2^w + 1 ≤ 2^w ∧
      logb 2 K ≤ (28*w+1) * logb 2 M + 56*(w:ℝ)^2 + 113*w + 4)) :
    let m : ℕ := ⌈logb 2 K⌉₊ + 1
    let η := γ / (12*(w:ℝ)^2*log (2/γ))
    K ^ η ≤ 8 * (1 + 2^(w+1)*(m:ℝ)) * M := by
  intro m η
  have hw' : 1 ≤ (w:ℝ) := by exact_mod_cast hw
  have hk' : 0 < K := by linarith
  have hm' : 0 < M := by linarith
  have hl : 2/3 ≤ log (2/γ) := by
    rw [log_div (by norm_num) hg.ne']
    linarith [log_two_gt_d9,log_le_sub_one_of_pos hg]
  let D := 12*(w:ℝ)^2*log (2/γ)
  have hd : 8 ≤ D := by
    unfold D
    nlinarith [mul_le_mul (show (1:ℝ) ≤ (w:ℝ)^2 by nlinarith) hl
      (by norm_num) (sq_nonneg _)]
  have dp : 0 < D := by linarith
  have en : 0 ≤ η := div_nonneg hg.le dp.le
  have es : η ≤ 1/8 := (div_le_iff₀ dp).mpr (by linarith)
  have ml := logb_nonneg (by norm_num : (1:ℝ)<2) hm
  have kl := logb_nonneg (by norm_num : (1:ℝ)<2) hk
  have simple : 8*M ≤ 8 * (1 + 2^(w+1)*(m:ℝ)) * M := by
    gcongr; nlinarith [show 0 ≤ (2:ℝ)^(w+1)*(m:ℝ) by positivity]
  rcases source with small|⟨miss,bound⟩
  · refine le_trans ?_ simple
    exact (rpow_le_self_of_one_le hk (by linarith : η ≤ 1)).trans (by linarith)
  by_cases low : logb 2 K ≤ 8
  · refine le_trans ?_ simple
    have t : K ^ η ≤ 2 := by
      apply (logb_le_logb (by norm_num : (1:ℝ)<2) (by positivity) (by norm_num)).mp
      rw [logb_rpow_eq_mul_logb_of_pos hk',logb_self_eq_one (by norm_num)]
      nlinarith [mul_le_mul es low kl (by norm_num)]
    linarith
  have m8 : 8 ≤ (m:ℝ) := by
    unfold m; push_cast; linarith [Nat.le_ceil (logb 2 K)]
  have cap : η * logb 2 K ≤ w + 7 + logb 2 M := by
    obtain ⟨a,b⟩ := price_factors hw hg h1 miss
    change γ / D * logb 2 K ≤ _
    rw [div_mul_eq_mul_div,div_le_iff₀ dp]
    unfold D
    linarith only [mul_le_mul_of_nonneg_left bound hg.le,
      mul_le_mul_of_nonneg_right a ml,b]
  have t : K ^ η ≤ (2:ℝ)^(w+7) * M := by
    apply (logb_le_logb (by norm_num : (1:ℝ)<2) (by positivity) (by positivity)).mp
    rw [logb_rpow_eq_mul_logb_of_pos hk',logb_mul (by positivity) hm'.ne',
      logb_pow,logb_self_eq_one (by norm_num)]
    push_cast; linarith
  refine t.trans (mul_le_mul_of_nonneg_right ?_ hm'.le)
  rw [pow_add,pow_succ (2:ℝ) w]
  linarith [mul_le_mul_of_nonneg_left m8 (show 0 ≤ (2:ℝ)^w by positivity)]

end
end AffineCoverRank.Flats
