module

public import PachRefineMomentPolicy

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Real

lemma exp_room {x t : ℝ} (xp : 0 < x) (tp : 0 ≤ t) (large : 4 ≤ t^2*x) :
    x ≤ exp (t*x) := by
  have hit := pow_le_pow_left₀ (by positivity : 0 ≤ t*x/2+1) (add_one_le_exp _) 2
  rw [← exp_nat_mul,Nat.cast_ofNat,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hit
  linarith only [hit,mul_le_mul_of_nonneg_right large xp.le,mul_nonneg tp xp.le]

lemma exp_tail {x s a : ℝ} (xp : 0 < x) (small : a ≤ s) (large : 4 ≤ (s-a)^2*x) :
    x*exp (-s*x) ≤ exp (-a*x) := by
  refine (mul_le_mul_of_nonneg_right (exp_room xp (sub_nonneg.mpr small) large)
    (exp_pos (-s*x)).le).trans_eq ?_
  rw [← exp_add,show (s-a)*x+ -s*x = -a*x by ring]

lemma exp_cheap {x s : ℝ} (hx : 688 ≤ x) (su : s ≤ 1) :
    20*exp (-x) ≤ 1 ∧ 10*exp (-x)^2 ≤ exp (-s*x)/2 := by
  have h : (20:ℝ) ≤ exp x := by linarith only [hx,add_one_le_exp x]
  have small : 20*exp (-x) ≤ 1 := by
    rw [exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)]
    exact h
  have ge : exp (-x) ≤ exp (-s*x) := exp_le_exp.mpr (by
    linarith only [mul_le_mul_of_nonneg_right su (by linarith only [hx] : 0 ≤ x)])
  exact ⟨small,by linarith only [ge,mul_le_mul_of_nonneg_right small (exp_pos (-x)).le]⟩

lemma reserve_cost {lam z : ℝ} (lp : 0 < lam) (lu : lam ≤ 1) (low : z ≤ lam/2) :
    exp (-lam) ≤ 1-z := by
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _),mul_comm (1-z)]
  refine le_trans ?_ (mul_le_mul (add_one_le_exp lam) (sub_le_sub_left low 1)
    (by linarith only [lu]) (exp_pos _).le)
  linarith only [mul_nonneg lp.le (sub_nonneg.mpr lu)]

lemma deficit_control {d : ℕ} (hd : 2 ≤ d) {a x e : ℝ} (xp : 0 ≤ x) (bound : x ≤ log d)
    (au : a ≤ 1) (ap : 0 ≤ a) (small : 16/e ≤ d) (ep : 0 < e) :
    let c := 1-1/(d:ℝ)^8
    exp (-(exp (-a*x))) ≤ c ∧ a/c ≤ a+e/16 := by
  intro c
  have dim : (2:ℝ) ≤ d := by exact_mod_cast hd
  have dp : (0:ℝ) < d := by positivity
  have pow : 2*d ≤ (d:ℝ)^8 := by
    calc
      _ ≤ (d:ℝ)^2 := by rw [sq]; exact mul_le_mul_of_nonneg_right dim dp.le
      _ ≤ _ := pow_le_pow_right₀ (by linarith only [dim] : (1:ℝ) ≤ d) (by decide)
  have tiny : 1/(d:ℝ)^8 ≤ (1/(d:ℝ))/2 := by
    exact (one_div_le_one_div_of_le (by positivity) pow).trans_eq (by ring)
  have less : 1/(d:ℝ) ≤ exp (-a*x) := by
    rw [one_div,← exp_log dp,← exp_neg]
    exact exp_le_exp.mpr (by linarith only [bound,mul_le_mul_of_nonneg_right au xp])
  have fee : exp (-(exp (-a*x))) ≤ c := reserve_cost (exp_pos _) (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ap) xp))
    (tiny.trans (div_le_div_of_nonneg_right less (by norm_num)))
  refine ⟨fee,(div_le_iff₀ ((exp_pos _).trans_le fee)).mpr ?_⟩
  have upper : 1/(d:ℝ) ≤ e/16 := by
    rw [div_le_div_iff₀ dp (by norm_num : (0:ℝ) < 16)]
    linarith only [(div_le_iff₀ ep).mp small]
  have epos : 0 ≤ 1/(d:ℝ)^8 := by positivity
  have fourth : 1/(d:ℝ)^8 ≤ 1/2 := one_div_le_one_div_of_le (by norm_num)
    (by linarith only [dim,pow])
  unfold c
  linarith only [tiny,upper,mul_le_mul_of_nonneg_right au epos,mul_le_mul_of_nonneg_left fourth ep.le]

end PachSelection.Refine
