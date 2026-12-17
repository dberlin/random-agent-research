import EntropyGrowth

/-! Tower slack before the restriction, uniformly over all feasible budgets. -/
noncomputable section
namespace GrowingBudget.Entropy
open Real Finset
variable {K : ℝ} {m : ℕ} {s : Scale}

theorem q_one (hk : 1 ≤ K) : 1 ≤ q K := by linarith [q_min hk]

theorem tower_log (K : ℝ) : log (tower K) = q K^15 * log 2 := by
  unfold tower
  rw [log_exp, q_pow, ← exp_log (show (0:ℝ) < (2:ℝ)^(15*cap K) by positivity), log_pow]
  push_cast
  rfl

theorem prob_log (hr : InRange K s) : -log s.p ≤ q K^12 * log 2 := by
  have h := hr.2.2
  rw [hr.1] at h
  rw [q_pow, ← exp_log (show (0:ℝ) < (2:ℝ)^(12*cap K) by positivity), log_pow]
  push_cast
  exact h

theorem tower_room (hk : 1 ≤ K) (hr : InRange K s) :
    32 * log (q K) - log s.p ≤ log (tower K)/2 := by
  have h : 256 * q K^12 ≤ q K^15 := by
    rw [show q K^15 = q K^3 * q K^12 by ring]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (show 256 ≤ q K by linarith [q_min hk]).trans (le_self_pow₀ (q_one hk) (by decide))
  have hq := log_le_sub_one_of_pos (q_pos K)
  have hu : q K ≤ q K^12 := le_self_pow₀ (q_one hk) (by decide)
  rw [tower_log]
  linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ log 2),
    mul_le_mul_of_nonneg_left half_le_log_two (by positivity : 0 ≤ q K^12),
    prob_log hr, hq, hu, q_pos K]

theorem tower_size (hk : 1 ≤ K) (hr : InRange K s) : q K^32 ≤ s.p * tower K := by
  have hq := q_pos K
  have hp := s.pos
  have ht : 0 < tower K := exp_pos _
  rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_mul hp.ne' ht.ne']
  push_cast
  have ht' : 0 ≤ log (tower K) := by rw [tower_log]; positivity
  linarith [tower_room hk hr]

theorem scale_size (hk : 1 ≤ K) (hr : InRange K s) (hm : tower K < m) :
    (2:ℝ)^(32*cap K) ≤ s.p*m := by
  rw [← q_pow]
  exact (tower_size hk hr).trans (mul_le_mul_of_nonneg_left hm.le s.pos.le)

theorem scale_deficit (hk : 1 ≤ K) (hr : InRange K s) (hm : tower K < m) :
    log (K*m+1) + ((segments K:ℝ)+1) * ((m:ℝ) / tower K * log 2) ≤
      s.p*m / (2:ℝ)^(16*cap K) := by
  have ht : 0 < tower K := exp_pos _
  have hmp := ht.trans hm
  have hp := s.pos
  have hq := q_pos K
  have hq' := q_min hk
  have hs := tower_size hk hr
  have hmk : q K ≤ tower K := calc
    _ ≤ q K^32 := le_self_pow₀ (q_one hk) (by decide)
    _ ≤ s.p * tower K := hs
    _ ≤ _ := mul_le_of_le_one_left ht.le s.le_one
  have hK : K ≤ cap K := by
    have hD : D K ≤ cap K := (Nat.le_mul_of_pos_left _ (by decide : 0 < 128)).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
    have h : K+1 ≤ (⌈K+1⌉₊:ℝ) := Nat.le_ceil _
    have : (D K : ℝ) ≤ cap K := by exact_mod_cast hD
    unfold D at this
    push_cast at this
    linarith
  have hkm : K+1 ≤ m := by linarith [q_large hk]
  have hkm' : log (K*m+1) ≤ 2*log m := by
    have e := log_le_log (show 0 < K*m+1 by positivity) (show K*m+1 ≤ (m:ℝ)^2 by nlinarith)
    rw [log_pow] at e
    norm_num at e
    exact e
  have hlog : 4 * log m ≤ exp (log m / 2) := by
    have h : 64 ≤ log m := by
      have hl := log_le_log ht hm.le
      rw [tower_log] at hl
      have hu : q K ≤ q K^15 := le_self_pow₀ (q_one hk) (by decide)
      linarith only [hl, hu, hq',mul_le_mul_of_nonneg_left half_le_log_two (by positivity : 0 ≤ q K^15)]
    nlinarith only [h, quadratic_le_exp_of_nonneg (by linarith : 0 ≤ log m / 2)]
  have hhalf : exp (log m / 2) ≤ s.p*m / q K^16 := by
    rw [← log_le_log_iff (exp_pos _) (by positivity), log_exp, log_div (by positivity) (by positivity),
      log_mul hp.ne' hmp.ne', log_pow]
    push_cast
    linarith only [tower_room hk hr, log_le_log ht hm.le, log_nonneg (q_one hk)]
  have hrq : (segments K:ℝ)+1 ≤ q K := by
    have h : segments K+1 ≤ 2^cap K := (Nat.le_self_pow (by have := deletion_large hk; omega) _).trans
      (mask_budget K)
    unfold q; exact_mod_cast h
  have hmul : 2 * ((segments K:ℝ)+1) * q K^16 ≤ s.p * tower K := by
    calc
      _ ≤ 2 * q K * q K^16 := by gcongr
      _ ≤ q K * q K * q K^16 := by gcongr; linarith
      _ = q K^18 := by ring
      _ ≤ q K^32 := pow_le_pow_right₀ (q_one hk) (by decide)
      _ ≤ _ := hs
  have hlast : 2 * (((segments K:ℝ)+1) * ((m:ℝ) / tower K * log 2)) ≤ s.p*m / q K^16 := by
    apply le_trans (b := 2 * (((segments K:ℝ)+1) * ((m:ℝ) / tower K * 1)))
    · gcongr; exact log_two_le
    field_simp
    linarith only [hmul]
  rw [← q_pow]
  linarith only [hlast,hhalf,hlog,hkm']

theorem scale_exception (hk : 1 ≤ K) (hr : InRange K s) (hm : tower K < m)
    {N : ℕ} (hn : 0 < N) (hd : log ((2:ℝ)^m / N) ≤ s.p*m / (2:ℝ)^(16*cap K)) :
    (2:ℝ)^m * exp (-(s.rate*m*log 2)) ≤ (N:ℝ) / (2:ℝ)^(16*cap K) := by
  have hq := q_pos K
  have hq' := q_min hk
  have hn' : 0 < (N:ℝ) := by positivity
  have hp := s.pos
  have hm' : 0 < (m:ℝ) := (show 0 < tower K from exp_pos _).trans hm
  have he : s.rate = s.p / q K^4 := by
    unfold Scale.rate Scale.x
    rw [hr.1, neg_sub, exp_sub,exp_log hp, q_pow, ← exp_log (show 0 < (2:ℝ)^(4*cap K) by positivity), log_pow]
    push_cast; rfl
  rw [he, ← q_pow, ← log_le_log_iff (by positivity) (by positivity), log_mul (by positivity) (exp_pos _).ne',
    log_exp, log_div hn'.ne' (by positivity), log_pow (q K)]
  rw [log_div (by positivity) hn'.ne', ← q_pow] at hd
  have hs := scale_size hk hr hm
  rw [← q_pow] at hs
  have h1 : 16*log (q K) ≤ s.p*m/q K^16 := by
    apply le_trans _ (div_le_div_of_nonneg_right hs (by positivity : 0 ≤ q K^16))
    rw [show q K^32 = q K^16 * q K^16 by ring, mul_div_cancel_right₀ _ (by positivity)]
    have h : 16*q K ≤ q K^2 := by nlinarith
    linarith only [log_le_sub_one_of_pos hq,h,pow_le_pow_right₀ (q_one hk) (show 2 ≤ 16 by decide)]
  have h2 : 2 * (s.p*m/q K^16) ≤ s.p / q K^4*m*log 2 := by
    have h : 2 ≤ q K^12 * log 2 := by
      have hu : q K ≤ q K^12 := le_self_pow₀ (q_one hk) (by decide)
      linarith only [hu,hq',mul_le_mul_of_nonneg_left half_le_log_two (by positivity : 0 ≤ q K^12)]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ s.p*m by positivity),h]
  push_cast
  linarith only [hd,h1,h2]

end GrowingBudget.Entropy
