module

public import NOFConstants
public import NOFIndex

@[expose] public section
noncomputable section
open Real
namespace NOF

variable {n q : ℕ} {V α : ℝ}

/-- Explicit big-O constants, valid as soon as q ≥ (k−1)². -/
theorem dimension_growth (hn : 0 < n) (hq : n < q) (hnq : n^2 ≤ q) (hv : 1 ≤ V) :
    threshold q (n+1) V ≤ (2:ℝ)^(n+1) * (100 * √V / log q + 1) := by
  have hv' : 0 < V := by linarith
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hq' : (1:ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hq0 : (0:ℝ) < q := by linarith
  have hlog := log_pos hq'
  have hden := log_pos ((one_lt_div hn').mpr (by exact_mod_cast hq : (n:ℝ)<q))
  have h2 : (0:ℝ) < log 2 := log_pos (by norm_num)
  have hhalf : log q ≤ 2 * log ((q:ℝ)/n) := by
    have h := log_le_log (by positivity : (0:ℝ)<(n:ℝ)^2) (by exact_mod_cast hnq : (n:ℝ)^2≤q)
    rw [log_pow] at h
    rw [log_div hq0.ne' hn'.ne']; norm_num at h; linarith
  have hs : 1 ≤ √V := by simpa using sqrt_le_sqrt hv
  have hvlog : log V ≤ 2 * √V := by
    have h := log_le_sub_one_of_pos (sqrt_pos.mpr hv')
    rw [log_sqrt hv'.le] at h; linarith
  have htop : (82 * √V + logb 2 (256 * q * V) + 6) * log 2 ≤ 100 * √V + log q := by
    rw [logb,log_mul (by positivity) hv'.ne',log_mul (by norm_num) hq0.ne',
      show (256:ℝ) = 2^8 by norm_num, log_pow]
    have he := log_two_lt_d9
    push_cast
    rw [add_mul,add_mul,div_mul_cancel₀ _ h2.ne']
    nlinarith [mul_le_mul_of_nonneg_left he.le (sqrt_nonneg V)]
  simp only [threshold,Nat.add_sub_cancel,logb]
  rw [div_div_eq_mul_div,div_le_iff₀ hden,pow_succ]
  rw [mul_assoc]
  calc
    _ ≤ (2:ℝ)^n * (100 * √V + log q) := mul_le_mul_of_nonneg_left htop (by positivity)
    _ = (2:ℝ)^n * (100 * √V / log q + 1) * log q := by field_simp
    _ ≤ (2:ℝ)^n * (100 * √V / log q + 1) * (2 * log ((q:ℝ)/n)) := by gcongr
    _ = _ := by ring

variable {Y : Type} [Fintype Y] [Nonempty Y] [Fact q.Prime]

theorem dimension_power (f : Task Y (ZMod q)) (hn : 0 < n) (hq : n < q) (hnq : n^2 ≤ q)
    (ha : 0 < α) (hv : prt f (1/4) ≤ (q:ℝ)^α) :
    threshold q (n+1) (prt f (1/4)) ≤
      (2:ℝ)^(n+1) * ((100 + 2/α) * (q:ℝ)^(α/2) / log q) := by
  have hq' : (1:ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hp : (0:ℝ) < q := by linarith
  have hlog := log_pos hq'
  have h := sqrt_le_sqrt hv
  rw [sqrt_eq_rpow ((q:ℝ)^α), ← rpow_mul hp.le, show α * (1/2) = α/2 by ring] at h
  have hl : log q ≤ 2/α * (q:ℝ)^(α/2) := by
    have t := log_le_sub_one_of_pos (rpow_pos_of_pos hp (α/2))
    rw [log_rpow hp] at t
    field_simp; linarith
  apply (dimension_growth hn hq hnq (one_le_prt LP.duality f (by norm_num))).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [le_div_iff₀ hlog,add_mul,div_mul_cancel₀ _ hlog.ne']; linarith

theorem dimension_small (f : Task Y (ZMod q)) (hn : 0 < n) (hq : n < q) (hnq : n^2 ≤ q)
    (hy : Fintype.card Y ≤ q) :
    threshold q (n+1) (prt f (1/4)) ≤ (2:ℝ)^(n+1) * (102 * √q / log q) := by
  have hv : prt f (1/4) ≤ (q:ℝ)^(1:ℝ) := by
    rw [rpow_one]; exact (sender_bound f (by norm_num)).trans (by exact_mod_cast hy)
  simpa only [sqrt_eq_rpow,div_one,show (100:ℝ)+2=102 by norm_num] using
    dimension_power f hn hq hnq (by norm_num) hv

theorem dimension_alpha (f : Task Y (ZMod q)) (hn : 0 < n) (hq : n < q) (hnq : n^2 ≤ q)
    (ha : 0 < α) (hc : (R f (1/4):ℝ) ≤ α * logb 2 q) :
    threshold q (n+1) (prt f (1/4)) ≤
      (2:ℝ)^(n+1) * ((100 + 2/α) * (q:ℝ)^(α/2) / log q) := by
  apply dimension_power f hn hq hnq ha
  have hp : 0 < q := hn.trans hq
  apply (alice_bound (alice_opt f (by norm_num))).trans
  rw [← rpow_natCast,← log_le_log_iff (by positivity) (by positivity),log_rpow (by norm_num),
    log_rpow (by positivity)]
  rw [logb,← mul_div_assoc,le_div_iff₀ (log_pos (by norm_num))] at hc
  exact hc

theorem dimension_loglog (f : Task Y (ZMod q)) (hn : 0 < n) (hq : n < q) (hnq : n^2 ≤ q)
    (hc : (R f (1/4):ℝ) ≤ α * logb 2 (log q)) :
    threshold q (n+1) (prt f (1/4)) ≤
      (2:ℝ)^(n+1) * (100 * (log q)^(α/2) / log q + 1) := by
  have hp : 0 < log q := log_pos (by exact_mod_cast (by omega : 1 < q))
  have hv : prt f (1/4) ≤ (log q)^α := by
    apply (alice_bound (alice_opt f (by norm_num))).trans
    rw [← rpow_natCast,← log_le_log_iff (by positivity) (by positivity),log_rpow (by norm_num),log_rpow hp]
    rw [logb,← mul_div_assoc,le_div_iff₀ (log_pos (by norm_num))] at hc
    exact hc
  have h := sqrt_le_sqrt hv
  rw [sqrt_eq_rpow ((log q)^α),← rpow_mul hp.le,show α * (1/2) = α/2 by ring] at h
  apply (dimension_growth hn hq hnq (one_le_prt LP.duality f (by norm_num))).trans
  gcongr
end NOF
