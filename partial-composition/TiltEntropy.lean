module

public import TiltProfile

@[expose] public section
noncomputable section
namespace PartialComposition.ProductLaw.Tilt.Homogeneous
open Real

/-- Binary relative entropy, with natural logarithms. -/
def divergence (p q : ℝ) := p*log (p/q) + (1-p)*log ((1-p)/(1-q))

def time (s r : ℝ) := (log ((1+s)/(1+r)) - log ((1-s)/(1-r)))/2

def level (s r : ℝ) := (log ((1+s)/(1+r)) + log ((1-s)/(1-r)))/2

lemma rate (s r : ℝ) :
    level s r + r*time s r = -divergence ((1+r)/2) ((1+s)/2) := by
  unfold divergence time level
  rw [show 1-(1+r)/2 = (1-r)/2 by ring,show 1-(1+s)/2 = (1-s)/2 by ring,
    div_div_div_cancel_right₀ (by norm_num : (2:ℝ) ≠ 0),
    div_div_div_cancel_right₀ (by norm_num : (2:ℝ) ≠ 0)]
  rw [show (1+r)/(1+s) = ((1+s)/(1+r))⁻¹ by rw [inv_div],
    show (1-r)/(1-s) = ((1-s)/(1-r))⁻¹ by rw [inv_div],log_inv,log_inv]
  ring

variable {r s b : ℝ}

lemma time_pos (hr : 0 < r) (hrs : r < s) (hs : s < 1) : 0 < time s r := by
  have h : (1-s)/(1-r) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have k : 1 < (1+s)/(1+r) := (one_lt_div (by linarith)).mpr (by linarith)
  exact div_pos (sub_pos.mpr (log_lt_log (div_pos (by linarith) (by linarith)) (h.trans k)))
    (by norm_num)

lemma axes (hr : 0 < r) (hrs : r < s) (hs : s < 1) :
    gain s (time s r) = exp (level s r) ∧
    s*cosh (time s r) - sinh (time s r) = r*exp (level s r) := by
  have h (a t : ℝ) (e : level s r + t = log (a)) (pa : 0 < a) :
      a * exp (-t) = exp (level s r) := by
    conv_lhs => lhs; rw [← exp_log pa,← e]
    rw [← exp_add,add_neg_cancel_right]
  have u := h ((1+s)/(1+r)) (time s r) (by unfold level time; ring)
    (div_pos (by linarith) (by linarith))
  have v := h ((1-s)/(1-r)) (-(time s r)) (by unfold level time; ring)
    (div_pos (by linarith) (by linarith))
  rw [div_mul_eq_mul_div,div_eq_iff (by linarith : 1+r ≠ 0)] at u
  rw [neg_neg,div_mul_eq_mul_div,div_eq_iff (by linarith : 1-r ≠ 0)] at v
  rw [gain,cosh_eq,sinh_eq]
  constructor <;> linarith only [u,v]

lemma parameters (h : s^2 = 1-b^2) (hr : 0 < r) (hrs : r < s) (hs : s < 1) :
    clip s b (time s r) = time s r ∧ gain s (time s r) = exp (level s r) ∧
      slope s (time s r) = r := by
  obtain ⟨u,v⟩ := axes hr hrs hs
  have act : active s b (time s r) := by
    apply (div_lt_iff₀ (by linarith : 0 < 1+s)).mpr
    have e (t : ℝ) : exp (-t)*(1+s) = gain s t + (s*cosh t-sinh t) := by
      rw [gain,cosh_eq,sinh_eq]; ring
    rw [e,v]
    exact lt_add_of_le_of_pos ((le_abs_self _).trans (gain_lower h _)) (mul_pos hr (exp_pos _))
  rw [clip,ite_eq_left act,slope,v,u,mul_div_cancel_right₀ _ (exp_pos _).ne']
  exact ⟨rfl,rfl,rfl⟩

end PartialComposition.ProductLaw.Tilt.Homogeneous
