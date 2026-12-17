import Peel
open Finset SharedSummaries Real
open scoped Classical
noncomputable section
namespace AlignedCells
variable {b u : ℕ} {W δ : ℝ}

theorem gap {x : ℝ} (hx : 1000 ≤ x) (i j : ℕ) (h : i < j) : 1000*x^i ≤ x^j := by
  have h0 : 0 < x := by linarith
  apply (mul_le_mul_of_nonneg_right hx (pow_nonneg h0.le i)).trans
  rw [← pow_succ']
  exact pow_le_pow_right₀ (by linarith) h

theorem times_exp {x y a b : ℝ} (hx : x ≤ exp a) (hy : y ≤ exp b) (hn : 0 ≤ y) : x*y ≤ exp (a+b) := by
  rw [exp_add]; exact mul_le_mul hx hy hn (exp_pos _).le

theorem power_exp {x a : ℝ} (hx : x ≤ exp a) (hn : 0 ≤ x) (k : ℕ) : x^k ≤ exp (k*a) := by
  rw [exp_nat_mul]; exact pow_le_pow_left₀ hn hx _

theorem two_exp : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]

theorem exp_self (x : ℝ) : x ≤ exp x := by linarith [add_one_le_exp x]

private theorem stage_exp {x : ℝ} (hx : 1000 ≤ x) :
    (2*(x^12*(2*(2*x^2+1)/x^6))-x^10)/(2*x^2) ≤ -2*x := by
  have hp : 0 < x := by linarith
  field_simp
  linarith only [gap hx 0 7 (by decide),gap hx 3 7 (by decide),gap hx 5 7 (by decide)]

private theorem loss_scale {x : ℝ} (hx : 1000 ≤ x) (hd : 2 ≤ δ*x) (hw : 0 < W) :
    (2*x^2/x^24*(x^6)^2*W + W/x^2)*x ≤ δ*W := by
  have hp : 0 < x := by linarith
  rw [show (2*x^2/x^24*(x^6)^2*W + W/x^2)*x = ((2+x^8)/x^9)*W by field_simp]
  apply mul_le_mul_of_nonneg_right _ hw.le
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ x^8),gap hx 0 8 (by decide)]

theorem valid_step (hu : (1000:ℝ) ≤ u) (hw : 0 < W) (hb : W ≤ exp (2*u))
    (hd : 2 ≤ δ*u) : Nonempty (Step W u ((u^32:ℕ):ℝ) δ) := by
  have up : 0 < u := by exact_mod_cast (by linarith : 0 < (u:ℝ))
  let x := (u:ℝ)
  have hx : 1000 ≤ x := hu
  have xp : 0 < x := by linarith
  refine ⟨⟨u^24,u^2,u^12,x^6,x^2,W/x^2,W/x^12,by repeat' first | constructor | positivity,?_,?_,?_⟩⟩
  · push_cast
    change 2*x ≤ x^2 ∧ 4*x^24*x ≤ x^32 ∧ W ≤ x^12*(W/x^12)
    refine ⟨by linarith [gap hx 1 2 (by decide)],by linarith [gap hx 25 32 (by decide),pow_pos xp 25],?_⟩
    rw [mul_div_cancel₀ _ (by positivity : x^12 ≠ 0)]
  · push_cast; exact loss_scale hx hd hw
  unfold stageCost
  push_cast
  have e1 : W/(W/x^12) = x^12 := by field_simp
  have e2 : W/x^2/(W/x^12) = x^10 := by field_simp
  rw [e1,e2]
  have hL := power_exp (exp_self x) xp.le 24
  have err := times_exp (times_exp hb hL (by positivity))
    (times_exp two_exp (le_refl (exp (-((x^2)^2)/2))) (exp_pos _).le) (by positivity)
  have guess := times_exp (times_exp hL (power_exp two_exp (by norm_num) (u^12)) (by positivity))
    (le_refl (exp (-(x^32)))) (exp_pos _).le
  push_cast at err guess
  have e3 : W*x^24*(2*exp (-((x^2)^2)/2)) ≤ exp (-2*x) := by
    apply err.trans; rw [exp_le_exp]
    change 2*x+24*x+(1 + -((x^2)^2)/2) ≤ -2*x
    linarith only [gap hx 1 4 (by decide),gap hx 0 4 (by decide)]
  have e4 : x^24*2^(u^12)*exp (-(x^32)) ≤ exp (-2*x) := by
    apply guess.trans; rw [exp_le_exp]
    change 24*x+x^12*1 + -(x^32) ≤ -2*x
    linarith only [gap hx 1 32 (by decide),gap hx 12 32 (by decide),xp]
  apply (add_le_add (add_le_add (exp_le_exp.mpr (stage_exp hx)) e3) e4).trans
  change _ ≤ exp (-x)
  rw [show -x = x + -2*x by ring,exp_add]
  linarith only [mul_le_mul_of_nonneg_right (show 3 ≤ exp x by linarith [exp_self x]) (exp_pos (-2*x)).le]

#print axioms valid_step
end AlignedCells
