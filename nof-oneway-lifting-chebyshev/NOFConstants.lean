module

public import NOFTransfer
public import NOFGadget

@[expose] public section
noncomputable section
open Real
namespace NOF

/-- Real-valued dimension threshold (before rounding up). -/
def threshold (q k : ℕ) (V : ℝ) :=
  (2:ℝ)^(k-1) * (82 * √V + logb 2 (256 * q * V) + 6) / logb 2 ((q:ℝ) / ((k-1:ℕ):ℝ))

def order (V : ℝ) := ⌈16 * √V⌉₊

variable {V W : ℝ} {q n r : ℕ}

theorem threshold_mono (hn : 0 < n) (hq : n < q) (hv : 1 ≤ V) (hw : V ≤ W) :
    threshold q (n+1) V ≤ threshold q (n+1) W := by
  have hq' : 0 < q := hn.trans hq
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h : 0 < logb 2 ((q:ℝ) / n) := by
    unfold logb; apply div_pos (log_pos _) (log_pos (by norm_num))
    exact (one_lt_div hn').mpr (by exact_mod_cast hq)
  have hv' : 0 < V := by linarith
  simp only [threshold, Nat.add_sub_cancel]
  apply div_le_div_of_nonneg_right _ h.le
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add_left (add_le_add (by gcongr) (logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (by positivity) (by gcongr))) _

theorem order_log (V : ℝ) : log (β ^ (4 * order V)) ≤ (82 * √V + 6) * log 2 := by
  have hb : 0 < β := by linarith [beta_one]
  have hb' : β ≤ (29:ℝ)/12 := by
    unfold β
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have h : β ^ 32 ≤ (2:ℝ)^41 := (pow_le_pow_left₀ hb.le hb' 32).trans (by norm_num)
  have hl := log_le_log (by positivity) h
  rw [log_pow,log_pow] at hl
  norm_num at hl
  have ho : (order V : ℝ) < 16 * √V + 1 := Nat.ceil_lt_add_one (by positivity)
  have h1 := mul_le_mul_of_nonneg_right ho.le (log_nonneg beta_one)
  have h2 := mul_le_mul_of_nonneg_left hl (sqrt_nonneg V)
  rw [log_pow]; push_cast
  linarith [log_pos (show (1:ℝ)<2 by norm_num)]

theorem order_error (hv : 1 ≤ V) : delta (order V) ^ 2 ≤ 1 / (2304 * V) := by
  have hp : 0 < V := by linarith
  have hs := Nat.le_ceil (16 * √V)
  change 16 * √V ≤ order V at hs
  have hd : delta (order V) ≤ 1 / (48 * √V) := by
    unfold delta tail
    field_simp
    nlinarith [pi_pos,mul_le_mul_of_nonneg_left hs pi_pos.le,
      mul_le_mul_of_nonneg_right pi_gt_three.le (sqrt_nonneg V)]
  apply (pow_le_pow_left₀ (delta_pos _).le hd 2).trans
  rw [div_pow, mul_pow, sq_sqrt hp.le]; norm_num

theorem disc_nn (hq : 1 ≤ q) (n r : ℕ) : 0 ≤ disc q n r := by
  exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hq)) (by positivity)

theorem dim_disc (hn : 0 < n) (hq : n < q) (hv : 1 ≤ V) (hr : threshold q (n+1) V ≤ r) :
    disc q n r ≤ 1 / (256 * V * β ^ (4 * order V)) := by
  have hv' : 0 < V := by linarith
  have hb : 0 < β := by linarith [beta_one]
  have hq' : 0 < q := hn.trans hq
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h2 : (0:ℝ) < log 2 := log_pos (by norm_num)
  have hl := log_pos ((one_lt_div hn').mpr (by exact_mod_cast hq : (n:ℝ)<q))
  simp only [threshold, Nat.add_sub_cancel, logb] at hr
  rw [div_le_iff₀ (div_pos hl h2)] at hr
  field_simp at hr
  have H : (82 * √V + 6) * log 2 + log (256 * q * V) ≤
      ((r:ℝ) / (2:ℝ)^n) * log ((q:ℝ)/n) := by
    field_simp; linarith
  have ht := order_log V
  unfold disc
  apply le_trans (mul_le_mul_of_nonneg_right (sub_le_self (q:ℝ) (by norm_num : (0:ℝ)≤1)) (by positivity))
  rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_rpow (by positivity), log_div (by positivity) (by positivity), log_div (by positivity) (by positivity),
    log_one, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)]
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_div (by positivity) (by positivity)] at H
  linarith

theorem parameters (hn : 0 < n) (hq : n < q) (hv : 1 ≤ V) (hr : threshold q (n+1) V ≤ r) :
    Parameters V (disc q n r) (order V) := by
  let B := β ^ (4 * order V)
  have hb : 1 ≤ B := one_le_pow₀ beta_one
  have hb' : 0 < B := by linarith
  have hv' : 0 < V := by linarith
  have hd := disc_nn (hn.trans hq) n r
  have hx : disc q n r ≤ 1 / (256 * V * B) := dim_disc hn hq hv hr
  have hs : disc q n r ≤ 1/80 := hx.trans (one_div_le_one_div_of_le (by norm_num) (by nlinarith))
  refine ⟨hv,hd,hs,?_⟩
  change (1 + 4 * B + 1/32)/2 * disc q n r + _ ≤ _
  apply le_trans (add_le_add (mul_le_mul (by linarith : (1 + 4 * B + 1/32)/2 ≤ 3*B) hx hd (by positivity))
    (mul_le_mul (mul_le_mul_of_nonneg_left (order_error hv) (by norm_num : (0:ℝ)≤132))
      (show 1 + disc q n r/2 ≤ 1 + 1/160 by linarith) (by positivity) (by positivity)))
  field_simp
  norm_num
end NOF
