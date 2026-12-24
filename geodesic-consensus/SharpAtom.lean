module

public import SplitAtoms
public import Mathlib.Analysis.SpecialFunctions.Stirling

@[expose] public section
namespace GeodesicConsensus.Split
open Real Stirling
open scoped Real Nat
noncomputable section

private def entropyTerm (x : ℝ) := x * log x

private lemma cell {x u v q : ℝ} (hx : 0 < x) (hu : 0 < u) (hv : 0 < v) (hq : 0 < q) :
    x * (log u + log v - log q - log x) ≤ u*v/q - x := by
  have t := log_le_sub_one_of_pos (show 0 < u*v/q/x by positivity)
  rw [log_div (by positivity) hx.ne',log_div (by positivity) hq.ne',log_mul hu.ne' hv.ne'] at t
  simpa only [mul_sub,mul_div_cancel₀ _ hx.ne',mul_one] using mul_le_mul_of_nonneg_left t hx.le

/-- Relative entropy of a positive 2 by 2 table against the product of its margins. -/
private lemma entropy {a b c d i j k l q : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hi : i = a+c) (hj : j = b+d) (hk : k = a+b) (hl : l = c+d) (hq : q = i+j) :
    entropyTerm i + entropyTerm j + entropyTerm k + entropyTerm l ≤
      entropyTerm a + entropyTerm b + entropyTerm c + entropyTerm d + entropyTerm q := by
  subst i j k l q
  let t := a+c+(b+d)
  have ht : 0 < t := by unfold t; positivity
  have sum : (a+c)*(a+b)/t + (b+d)*(a+b)/t + (a+c)*(c+d)/t + (b+d)*(c+d)/t = t := by
    rw [← add_div,← add_div,← add_div,div_eq_iff ht.ne']; unfold t; ring
  have s := add_le_add (add_le_add (cell ha (add_pos ha hc) (add_pos ha hb) ht)
    (cell hb (add_pos hb hd) (add_pos ha hb) ht)) (add_le_add
    (cell hc (add_pos ha hc) (add_pos hc hd) ht) (cell hd (add_pos hb hd) (add_pos hc hd) ht))
  unfold entropyTerm
  unfold t at sum s
  linarith only [s,sum]

private lemma residual {m n : ℕ} (hm : 0 < m) (mn : m ≤ n) :
    log (stirlingSeq n) ≤ log (stirlingSeq m) := by
  cases m with
  | zero => omega
  | succ m =>
    cases n with
    | zero => omega
    | succ n => exact log_stirlingSeq'_antitone (show m ≤ n by omega)

private lemma expand {n : ℕ} (hn : 0 < n) :
    log (n ! : ℝ) = log (stirlingSeq n) + (log 2 + log n)/2 + entropyTerm n - n := by
  rw [log_stirlingSeq_formula,log_mul (by norm_num) (by positivity),
    log_div (by positivity) (exp_pos _).ne',log_exp,entropyTerm]
  ring

/-- A finite local bound with the sharp Gaussian constant. The four numerator
Stirling corrections are paired cyclically with four smaller cell counts.
Only the correction for the total population is left. -/
theorem factorial_atom {a b c d i j k l q : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hi : i = a+c) (hj : j = b+d)
    (hk : k = a+b) (hl : l = c+d) (hq : q = i+j) :
    (((i ! : ℝ) * j ! * k ! * l !) / ((a ! : ℝ) * b ! * c ! * d ! * q !))^2 *
      (2*π*q*a*b*c*d) ≤ (i:ℝ)*j*k*l := by
  have ip : 0 < i := by omega
  have jp : 0 < j := by omega
  have kp : 0 < k := by omega
  have lp : 0 < l := by omega
  have qp : 0 < q := by omega
  have corr := log_le_log (by positivity) (sqrt_pi_le_stirlingSeq qp.ne')
  rw [log_sqrt pi_pos.le] at corr
  have en := entropy (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb) (Nat.cast_pos.mpr hc)
    (Nat.cast_pos.mpr hd) (i := i) (j := j) (k := k) (l := l) (q := q)
    (by exact_mod_cast hi) (by exact_mod_cast hj) (by exact_mod_cast hk)
    (by exact_mod_cast hl) (by exact_mod_cast hq)
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  simp (disch := positivity) only [log_mul,log_div,log_pow,expand ip,expand jp,expand kp,
    expand lp,expand ha,expand hb,expand hc,expand hd,expand qp,Nat.cast_ofNat]
  have total : (i:ℝ)+j+k+l = a+b+c+d+(q:ℝ) := by exact_mod_cast (show i+j+k+l = a+b+c+d+q by omega)
  linarith only [en,total,corr,residual ha (show a ≤ i by omega),residual hc (show c ≤ l by omega),
    residual hd (show d ≤ j by omega),residual hb (show b ≤ k by omega)]

end
end GeodesicConsensus.Split
