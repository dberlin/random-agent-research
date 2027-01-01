module

public import PachRefineMomentScalars

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Real

lemma margin_parameters {x e A : ℝ} (ep : 0 < e) (eu : e < 1/100)
    (hx : 688 ≤ x) (room : 10000 ≤ e*x) (ap : 0 ≤ A) (au : A ≤ (1/6-e)+e/16) :
    let a := 1/6-e
    Margin x (a+e/4) (1/4-e/2) (a/2+e/4) (5/12-(a/2+e)) A (e/64) := by
  intro a
  have xn : 0 ≤ x := by linarith only [hx]
  have bound := mul_le_mul_of_nonneg_right au xn
  unfold a
  refine ⟨by linarith only [hx],ap,by linarith only [au,ep],by positivity,by linarith only [eu],?_,?_,?_⟩
  · linarith only [bound,room]
  · linarith only [bound,room]
  linarith only [room]

lemma policy_parameters {d : ℕ} {x e : ℝ} (ep : 0 < e) (eu : e < 1/100)
    (hd : 2 ≤ d) (hx : 688 ≤ x) (room : 10000 ≤ e*x) (tail : 16384 ≤ e^2*x)
    (size : 16/e ≤ d) (upper : x ≤ log d) :
    let a := 1/6-e
    Policy d x (1/4-e/2) (a/2+e/4) a (5/12-(a/2+e)) (a+e/4) (e/64)
      (1-1/(d:ℝ)^8) (exp (-(a+e)*x)) (exp (-(5/6)*x)) := by
  intro a
  have xp : 0 < x := by linarith only [hx]
  have ap : 0 < a := by unfold a; linarith only [eu]
  have au : a ≤ 1/3 := by unfold a; linarith only [ep]
  obtain ⟨fee,cmp⟩ := deficit_control hd xp.le upper (au.trans (by norm_num)) ap.le size ep
  have margin := margin_parameters ep eu hx room (div_nonneg ap.le ((exp_pos _).trans_le fee).le) cmp
  obtain ⟨tiny,cheap⟩ := exp_cheap (s := a+e/4) hx (by linarith only [au,eu])
  refine ⟨hd,hx,by linarith only [eu],by linarith only [ep],?_,?_,ap,by positivity,?_,margin,
    exp_pos _,?_,?_,?_,rfl,tiny,cheap,?_,?_,?_,?_,?_,?_,fee⟩
  · unfold a; linarith only [eu]
  · unfold a; linarith only [eu]
  · unfold a; linarith only [eu]
  · rw [neg_mul,exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (le_trans (by
      unfold a; linarith only [hx]) (add_one_le_exp _))
  · exact exp_le_exp.mpr (by linarith only [hx])
  · exact exp_le_one_iff.mpr (by linarith only [hx])
  · rw [log_mul (by norm_num) (exp_pos _).ne',log_exp]
    linarith only [room,log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]
  · rw [log_exp]; unfold a; linarith only [room,hx]
  · rw [log_exp]; unfold a; linarith only [room]
  · linarith only [tail]
  · apply exp_tail xp (by linarith only [ep] : a ≤ a+e/4)
    linarith only [tail]
  have h := exp_tail xp (by linarith only [ep] : a ≤ a+e) (by linarith only [tail])
  exact (mul_le_mul_of_nonneg_left (by linarith only [mul_le_mul_of_nonneg_right au xp.le] :
    3*(a*x) ≤ x) (exp_pos _).le).trans ((mul_comm _ _).le.trans h)

end PachSelection.Refine
