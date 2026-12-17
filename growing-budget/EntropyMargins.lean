import EntropyScale
import Mathlib.Data.Nat.Choose.Bounds

/-! Binomial avoidance and the two asymmetric counting margins. -/
noncomputable section
namespace GrowingBudget.Entropy
open Real Finset

variable {M a b c z : ℕ} {K : ℝ}

theorem avoid_bound (hM : 0 < M) (hb : 4*b ≤ M) (hc : 4*c ≤ M)
    (loss : 4*(c:ℝ)*b ≤ (a:ℝ)/2048*M) :
    (M.choose b:ℝ) ≤ exp (a/2048:ℝ) * (M-c).choose b := by
  have hp : 0 < (M:ℝ) := by positivity
  let v : ℝ := 4*c/M
  have hv : 0 ≤ v := by unfold v; positivity
  have aux (i : ℕ) (hi : i ≤ b) : (M.choose i:ℝ) ≤ (v+1)^i * (M-c).choose i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have e (N : ℕ) : (N.choose (i+1):ℝ) * (i+1) = N.choose i * ((N-i:ℕ):ℝ) := by
        exact_mod_cast Nat.choose_succ_right_eq N i
      have h : ((M-i:ℕ):ℝ) ≤ (v+1)*((M-c-i:ℕ):ℝ) := by
        rw [Nat.cast_sub (by omega : i ≤ M), Nat.cast_sub (by omega : i ≤ M-c),
          Nat.cast_sub (by omega : c ≤ M)]
        have t : 2*(c:ℝ)+2*i ≤ M := by exact_mod_cast (show 2*c+2*i ≤ M by omega)
        unfold v
        field_simp
        nlinarith only [mul_le_mul_of_nonneg_right t (Nat.cast_nonneg (α := ℝ) c),
          mul_nonneg hp.le (Nat.cast_nonneg (α := ℝ) c)]
      apply le_of_mul_le_mul_right _ (show (0:ℝ) < i+1 by positivity)
      rw [e, mul_assoc, e, pow_succ]
      apply (mul_le_mul (ih (by omega)) h (by positivity) (by positivity)).trans_eq
      ring
  refine (aux b le_rfl).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  refine (pow_le_pow_left₀ (by positivity) (add_one_le_exp v) b).trans ?_
  rw [← exp_nat_mul, exp_le_exp]
  unfold v
  field_simp
  linarith only [loss]

theorem choose_cost (hk : 1 ≤ K) (hm : (M:ℝ) ≤ q K^3 * a) :
    (M.choose a:ℝ) ≤ exp (4*cap K*a) := by
  have hq := q_pos K
  have hu : (a:ℝ)^a / a.factorial ≤ exp a := by
    refine le_trans ?_ (sum_le_exp_of_nonneg (Nat.cast_nonneg a) (a+1))
    exact single_le_sum (f := fun i => (a:ℝ)^i / i.factorial) (fun i _ => by positivity)
      (mem_range.mpr (Nat.lt_succ_self a))
  calc
    _ ≤ (M:ℝ)^a/a.factorial := Nat.choose_le_pow_div _ _
    _ ≤ (q K^3 * a)^a / a.factorial := by gcongr
    _ = (q K^3)^a * ((a:ℝ)^a / a.factorial) := by rw [mul_pow, mul_div_assoc]
    _ ≤ (q K^3)^a * exp a := mul_le_mul_of_nonneg_left hu (by positivity)
    _ ≤ _ := by
      rw [← log_le_log_iff (by positivity) (exp_pos _), log_mul (by positivity) (exp_pos _).ne',
        log_exp, log_exp, log_pow, log_pow, q_log]
      push_cast
      have hH : (1:ℝ) ≤ cap K := by exact_mod_cast cap_pos hk
      nlinarith only [mul_le_mul_of_nonneg_right hH (Nat.cast_nonneg (α := ℝ) a),
        mul_le_mul_of_nonneg_left log_two_le (show 0 ≤ (cap K : ℝ)*a by positivity)]

def completions (a : ℕ) : ℕ := ⌊exp (((a:ℝ)*log 2) - (a:ℝ)/1024)⌋₊

theorem comp_upper (a : ℕ) : (completions a:ℝ) ≤ exp ((a:ℝ)*log 2-a/1024) :=
  Nat.floor_le (exp_pos _).le

theorem comp_lower (ha : 2^14 ≤ (a:ℝ)) :
    3 * exp ((a:ℝ)/2048) * side a ≤ (completions a:ℝ) := by
  have h : (6:ℝ) * exp ((a:ℝ)/2048) * side a ≤ exp ((a:ℝ)*log 2-a/1024) := by
    unfold side
    rw [← log_le_log_iff (by positivity) (exp_pos _), log_mul (by positivity) (exp_pos _).ne',
      log_mul (by positivity) (exp_pos _).ne', log_exp, log_exp, log_exp]
    linarith only [ha, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6),
      mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg (α := ℝ) a)]
  have hh : 1 ≤ exp ((a:ℝ)/2048) * side a := by
    unfold side
    exact one_le_mul_of_one_le_of_one_le (one_le_exp (by positivity)) (one_le_exp (by positivity))
  unfold completions
  linarith only [h, hh, Nat.lt_floor_add_one (exp ((a:ℝ)*log 2-a/1024))]

theorem white_bound (hk : 1 ≤ K) (ha : 2^14 ≤ (a:ℝ))
    (hm : (M:ℝ) ≤ q K^3 * a) (hb : b = 2^15 * cap K * a) (hb' : b ≤ M)
    (hz : 0 < z) (hz' : (M:ℝ)*log 2 - a - log (32*q K) ≤ log z) :
    3 * exp ((a:ℝ)/2048) * ((M.choose a:ℝ)*2^(M-b)) * side b ≤ z := by
  have hq := q_pos K
  apply le_trans (b := 3 * exp ((a:ℝ)/2048) * (exp (4*cap K*a)*2^(M-b)) * side b)
  · have hs : 0 ≤ side b := (exp_pos _).le
    gcongr
    exact choose_cost hk hm
  unfold side
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (exp_pos _).ne',
    log_mul (by positivity) (by positivity),log_mul (by positivity) (exp_pos _).ne',
    log_mul (exp_pos _).ne' (by positivity),log_exp,log_exp,log_exp,log_pow,Nat.cast_sub hb']
  apply le_trans _ hz'
  rw [log_mul (by norm_num) hq.ne',q_log,hb]
  push_cast
  have hH : (1:ℝ) ≤ cap K := by exact_mod_cast cap_pos hk
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 32),
    mul_le_mul_of_nonneg_left log_two_le (Nat.cast_nonneg (α := ℝ) (cap K)),
    mul_le_mul_of_nonneg_left half_le_log_two (show 0 ≤ (cap K:ℝ)*a by positivity),
    mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) (cap K)),
    mul_le_mul_of_nonneg_right hH (Nat.cast_nonneg (α := ℝ) a),ha]

theorem packing_margins (hk : 1 ≤ K) (ha : 2^14 ≤ (a:ℝ)) (hM : 0 < M)
    (hm : (M:ℝ) ≤ q K^3 * a) (hb : b = 2^15 * cap K * a) (hb' : 4*b ≤ M) (hc : 4*c ≤ M)
    (loss : 4*(c:ℝ)*b ≤ (a:ℝ)/2048*M)
    (hz : 0 < z) (hz' : (M:ℝ)*log 2 - a - log (32*q K) ≤ log z) :
    Margins M a b c (completions a) z := by
  have bound := avoid_bound hM hb' hc loss
  have d := comp_lower ha
  have hs : 0 < side a := exp_pos _
  have ht : 0 < side b := exp_pos _
  have hd : 0 < completions a := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) d)
  have hp : 0 < (M-c).choose b := Nat.choose_pos (by omega)
  refine ⟨by positivity,?_,?_⟩
  · calc
      _ ≤ 3 * (exp ((a:ℝ)/2048) * (M-c).choose b) * side a := by gcongr
      _ = (3 * exp ((a:ℝ)/2048) * side a) * (M-c).choose b := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right d (by positivity)
  · have h := white_bound hk ha hm hb (by omega) hz hz'
    calc
      _ ≤ 3 * (exp ((a:ℝ)/2048) * (M-c).choose b) * ((M.choose a:ℝ)*2^(M-b)) * side b := by gcongr
      _ = (3 * exp ((a:ℝ)/2048) * ((M.choose a:ℝ)*2^(M-b)) * side b) * (M-c).choose b := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)

#print axioms packing_margins
end GrowingBudget.Entropy
