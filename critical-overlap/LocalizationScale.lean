module
public import OptEntropy

@[expose] public section
namespace CriticalOverlap
noncomputable section
open Real Filter
open scoped Topology

def localHeight (n : ℕ) : ℝ := 2 * logLength n

def localRadius (n : ℕ) : ℕ := ⌈(logLength n)^24⌉₊

def localMargin (n : ℕ) : ℕ := min n ⌊(n:ℝ) / (logLength n)^8⌋₊

lemma localMargin_le (n : ℕ) : localMargin n ≤ n := min_le_left _ _

lemma localHeight_nonneg (n : ℕ) : 0 ≤ localHeight n :=
  mul_nonneg (by norm_num) (logLength_nonneg n)

/-- The floor costs at most one in the margin. On the two sides of the split,
the corresponding square roots differ by a factor of order `logLength n ^ 4`. -/
private lemma margin_roots : ∀ᶠ n : ℕ in atTop,
    let l := logLength n
    let R := localMargin n
    1 ≤ l ∧ l^4 * √(R+1:ℝ) ≤ 2 * √((n-R:ℕ)+1:ℝ) ∧
      √(n+1:ℝ) ≤ 2 * l^4 * √(R+1:ℝ) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hlim := (tendsto_pow_log_div_mul_add_atTop 1 (-1) 8 one_ne_zero).comp ht
  filter_upwards [logLength_tendsto.eventually_ge_atTop 2, eventually_gt_atTop 0,
    hlim.eventually_le_const zero_lt_one] with n hl hn hlim
  let l := logLength n
  let R := localMargin n
  have hl1 : 1 ≤ l := le_trans (by norm_num) hl
  have hl0 : 0 < l := zero_lt_one.trans_le hl1
  have hl8 : 2 ≤ l^8 := hl.trans (by simpa using pow_le_pow_right₀ hl1 (by decide : 1 ≤ 8))
  have hn8 : l^8 ≤ n := by
    change l^8 / (1 * ((n:ℝ)+1) + -1) ≤ 1 at hlim
    rw [show 1 * ((n:ℝ)+1) + -1 = n by ring, div_le_one (by positivity)] at hlim
    exact hlim
  have hR : R = ⌊(n:ℝ)/l^8⌋₊ :=
    min_eq_right (Nat.floor_le_of_le (div_le_self (by positivity) (one_le_pow₀ hl1)))
  have hlo : (R:ℝ) * l^8 ≤ n := by
    rw [hR, ← le_div_iff₀ (by positivity)]
    exact Nat.floor_le (by positivity)
  have hhi : (n:ℝ) < ((R:ℝ)+1) * l^8 := by
    rw [hR, ← div_lt_iff₀ (by positivity)]
    exact Nat.lt_floor_add_one _
  have hr : 2 * (R:ℝ) ≤ n := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hl8 (Nat.cast_nonneg _)).trans hlo
  refine ⟨hl1, ?_, ?_⟩
  · change l^4 * √(R+1:ℝ) ≤ 2 * √((n-R:ℕ)+1:ℝ)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, ← pow_mul, show (4:ℕ)*2 = 8 by decide, sq_sqrt (by positivity),
      mul_pow, sq_sqrt (by positivity), Nat.cast_sub (show R ≤ n from localMargin_le n)]
    linarith only [hr, hlo, hn8]
  · change √(n+1:ℝ) ≤ 2 * l^4 * √(R+1:ℝ)
    rw [sqrt_le_left (by positivity), mul_pow, mul_pow, ← pow_mul, show (4:ℕ)*2 = 8 by decide,
      sq_sqrt (by positivity)]
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith only [hhi, hn1]

/-- The two end intervals have negligible mass even with the height penalty. -/
theorem localization_edge_tendsto : Tendsto (fun n : ℕ =>
    let h := localHeight n
    let R := localMargin n
    (1+h)^2 * √(R+1:ℝ) / √((n-R:ℕ)+1:ℝ)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (logLength_tendsto.const_div_atTop 18)
  · exact Eventually.of_forall fun _ => by dsimp only; positivity
  filter_upwards [margin_roots] with n hn
  let l := logLength n
  let R := localMargin n
  have hl : 1 ≤ l := hn.1
  have hh : 1 + localHeight n ≤ 3*l := by change 1 + 2*l ≤ 3*l; linarith only [hl]
  have hh0 := localHeight_nonneg n
  dsimp only
  rw [div_le_div_iff₀ (by positivity) (zero_lt_one.trans_le hl)]
  calc
    _ ≤ (3*l)^2 * √(R+1:ℝ) * l := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hh 2) (sqrt_nonneg _)) (zero_le_one.trans hl)
    _ = 9 * (l^3 * √(R+1:ℝ)) := by ring
    _ ≤ 9 * (l^4 * √(R+1:ℝ)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hl (by decide)) (sqrt_nonneg _)) (by norm_num)
    _ ≤ 9 * (2 * √((n-R:ℕ)+1:ℝ)) := mul_le_mul_of_nonneg_left hn.2.1 (by norm_num)
    _ = _ := by ring

/-- Away from the ends, the radius beats the polynomial height loss. -/
theorem localization_separated_tendsto : Tendsto (fun n : ℕ =>
    let h := localHeight n
    let D := localRadius n
    let R := localMargin n
    (1+h)^2 * (1+2*h) * √(n+1:ℝ) / (√(D+1:ℝ) * √(R+1:ℝ))) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (logLength_tendsto.const_div_atTop 90)
  · exact Eventually.of_forall fun n => by have := localHeight_nonneg n; dsimp only; positivity
  filter_upwards [margin_roots] with n hn
  let l := logLength n
  let R := localMargin n
  have hl : 1 ≤ l := hn.1
  have hl0 := zero_lt_one.trans_le hl
  have hh0 := localHeight_nonneg n
  have hh : 1 + localHeight n ≤ 3*l := by change 1 + 2*l ≤ 3*l; linarith only [hl]
  have hh' : 1 + 2*localHeight n ≤ 5*l := by change 1 + 2*(2*l) ≤ 5*l; linarith only [hl]
  have hD : l^8 ≤ √(localRadius n+1:ℝ) := by
    apply le_sqrt_of_sq_le
    rw [← pow_mul]
    exact ((pow_le_pow_right₀ hl (by decide : 8*2 ≤ 24)).trans (Nat.le_ceil _)).trans
      (le_add_of_nonneg_right zero_le_one)
  dsimp only
  rw [div_le_div_iff₀ (by positivity) hl0]
  calc
    _ ≤ (3*l)^2 * (5*l) * (2 * l^4 * √(R+1:ℝ)) * l := by
      have hs : √(n+1:ℝ) ≤ 2 * l^4 * √(R+1:ℝ) := hn.2.2
      gcongr
    _ = 90 * (l^8 * √(R+1:ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hD (sqrt_nonneg _)) (by norm_num)

/-- The two word-length factors exactly cancel the exponential penalty. -/
lemma localHeight_exp (n : ℕ) : (n+1:ℝ) * exp (-localHeight n) * (n+1:ℝ) = 1 := by
  rw [localHeight, logLength, exp_neg, two_mul, exp_add, exp_log (by positivity), mul_right_comm]
  exact mul_inv_cancel₀ (by positivity)

/-- The logarithm of the local count and load bound is sublogarithmic in `n`. -/
theorem localization_entropy_tendsto {C M : ℝ} (hC : 0 < C) (hM : 0 ≤ M) :
    Tendsto (fun n : ℕ =>
      let l := logLength n
      let h := localHeight n
      let D : ℝ := localRadius n
      (1 + log ((2*D+1) * (C*(1+(h+D*M))) + ((n+1:ℝ)*exp (-h))*(n+1:ℝ))) / l)
      atTop (𝓝 0) := by
  let K := 5*C*(3+2*M)+1
  have hK : 0 < K := by unfold K; positivity
  have upper := (logLength_tendsto.const_div_atTop (1 + log K)).add
    ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp logLength_tendsto).const_mul 48)
  rw [mul_zero, add_zero] at upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
  · filter_upwards with n
    have hh := localHeight_nonneg n
    dsimp only
    rw [localHeight_exp]
    exact div_nonneg (add_nonneg zero_le_one (log_nonneg (le_add_of_nonneg_left
      (by positivity)))) (logLength_nonneg n)
  filter_upwards [logLength_tendsto.eventually_ge_atTop 1] with n hl
  let l := logLength n
  let h := localHeight n
  let D : ℝ := localRadius n
  have hl0 : 0 < l := zero_lt_one.trans_le hl
  have hh : 0 ≤ h := localHeight_nonneg n
  have hd : 0 ≤ D := Nat.cast_nonneg _
  have h1 : 1 ≤ l^24 := one_le_pow₀ hl
  have hD : D ≤ 2*l^24 := by
    have hc : D < l^24 + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [h1,hc]
  have hcount : 2*D+1 ≤ 5*l^24 := by linarith only [hD,h1]
  have hload : 1+(h+D*M) ≤ (3+2*M)*l^24 := by
    have he : l ≤ l^24 := by simpa using pow_le_pow_right₀ hl (by decide : 1 ≤ 24)
    change 1+(2*l+D*M) ≤ _
    linarith only [h1, he, mul_le_mul_of_nonneg_right hD hM]
  have hb : (2*D+1)*(C*(1+(h+D*M))) + 1 ≤ K*l^48 := by
    calc
      _ ≤ 5*l^24 * (C*((3+2*M)*l^24)) + l^48 := add_le_add
        (mul_le_mul hcount (mul_le_mul_of_nonneg_left hload hC.le) (by positivity) (by positivity))
        (one_le_pow₀ hl)
      _ = _ := by unfold K; ring
  have hlog := log_le_log (by positivity) hb
  rw [log_mul hK.ne' (by positivity), log_pow] at hlog
  push_cast at hlog
  dsimp only
  rw [localHeight_exp]
  change (1 + log ((2*D+1)*(C*(1+(h+D*M))) + 1)) / l ≤ (1+log K)/l + 48*(log l/l)
  rw [← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [hlog]) hl0.le

end
end CriticalOverlap
