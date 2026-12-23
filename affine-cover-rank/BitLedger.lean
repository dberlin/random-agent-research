import SelectNumerics
import MaskBudget

/-! A running bound for the cost of simultaneous hashes. The step from
w to floor(w/2) releases enough credit to pay for the whole batch. -/
namespace AffineCoverRank.Flats
open Real
noncomputable section
variable {J L : ℝ} {w b t a : ℕ}

def credit (L J : ℝ) (w : ℕ) := 16 * L * (J + logb 2 w + 5) / w

lemma credit_pos (hl : 8 ≤ L) (hj : 1 ≤ J) (hw : 1 ≤ w) : 0 ≤ credit L J w := by
  have := logb_nonneg (by norm_num : (1:ℝ) < 2) (show 1 ≤ (w:ℝ) by exact_mod_cast hw)
  have : 0 < L := by linarith
  have : 0 < J := by linarith
  unfold credit; positivity

lemma credit_step (hl : 8 ≤ L) (hj : 1 ≤ J) (hw : 2 ≤ w)
    (ht : (t:ℝ)*w ≤ 8*L) (ha : (a:ℝ) ≤ 1 + 2*J + 2*logb 2 w) :
    credit L J w + ((t*a:ℕ):ℝ) ≤ credit L J (w/2) := by
  let v := w/2
  have hv : 1 ≤ v := by unfold v; omega
  have hv0 : 0 < (v:ℝ) := by exact_mod_cast (show 0 < v by omega)
  have hw0 : 0 < (w:ℝ) := by exact_mod_cast (show 0 < w by omega)
  have h1 : 2*(v:ℝ) ≤ w := by exact_mod_cast (show 2*v ≤ w by unfold v; omega)
  have h2 : (w:ℝ) ≤ 4*v := by exact_mod_cast (show w ≤ 4*v by unfold v; omega)
  have lg := logb_le_logb_of_le (b := 2) (by norm_num) hw0 h2
  rw [logb_mul (by norm_num) hv0.ne',show (4:ℝ)=2*2 by norm_num,
    logb_mul (by norm_num) (by norm_num),logb_self_eq_one (by norm_num)] at lg
  have ln := logb_nonneg (by norm_num : (1:ℝ) < 2) (show 1 ≤ (v:ℝ) by exact_mod_cast hv)
  have lp : 0 < L := by linarith
  have num : 0 ≤ 16 * L * (J + logb 2 v + 5) := by
    apply mul_nonneg (by positivity); linarith
  have high : 32*L*(J+logb 2 v+5)/(w:ℝ) ≤ credit L J v := by
    unfold credit
    rw [div_le_div_iff₀ hw0 hv0]
    linarith only [mul_le_mul_of_nonneg_left h1 num]
  refine le_trans ?_ high
  unfold credit
  rw [Nat.cast_mul,le_div_iff₀ hw0,add_mul,div_mul_cancel₀ _ hw0.ne']
  linarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ (a:ℝ) by positivity),
    mul_le_mul_of_nonneg_left ha lp.le,mul_le_mul_of_nonneg_left lg lp.le,lp]

/-- At the exit width the ledger is bounded by the geometric-series
estimate in the paper. For larger widths use the zero-price step. -/
theorem credit_cap (hl : 8 ≤ L) (hj : 1 ≤ J)
    (hb : 2 ^ 18 * J ≤ (b:ℝ)) (hb' : (b:ℝ) ≤ 2 ^ 18 * J + 1)
    (hw : b ≤ 2*w) : credit L J w ≤ L/32 := by
  have big : (16:ℝ) ≤ b := by linarith
  have bn : 16 ≤ b := by exact_mod_cast big
  have lp : 0 < L := by linarith
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    have wh : 2 ≤ w := by omega
    have wn : 1 ≤ (w:ℝ) := by exact_mod_cast (show 1 ≤ w by omega)
    have wp : 0 < (w:ℝ) := by linarith
    by_cases less : b < w
    · have lg := logb_nonneg (by norm_num : (1:ℝ)<2) wn
      have step := credit_step (w := w) (t := 0) (a := 0) hl hj wh (by simp; linarith)
        (by push_cast; linarith)
      simp only [zero_mul,Nat.cast_zero,add_zero] at step
      exact step.trans (ih (w/2) (by omega) (by omega))
    have bp : 0 < (b:ℝ) := by linarith
    have log4 := logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num : (0:ℝ)<4)
      (show (4:ℝ) ≤ b by linarith)
    rw [show (4:ℝ)=2*2 by norm_num,logb_mul (by norm_num) (by norm_num),
      logb_self_eq_one (by norm_num)] at log4
    have logle := logb_le_logb_of_le (b := 2) (by norm_num) wp
      (Nat.cast_le.mpr (le_of_not_gt less))
    have cost := hash_budget hj hb hb'
    rw [div_lt_iff₀ bp] at cost
    have bw : (b:ℝ) ≤ 2*w := by exact_mod_cast hw
    unfold credit
    rw [div_le_iff₀ wp]
    rw [div_mul_eq_mul_div]
    linarith only [mul_le_mul_of_nonneg_left (show 16*(J+logb 2 w+5) ≤ (w:ℝ)/32 by
      linarith only [cost,bw,hj,logle,log4]) lp.le]

end
end AffineCoverRank.Flats
