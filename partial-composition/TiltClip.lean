module

public import TiltEllipse

@[expose] public section
noncomputable section
namespace PartialComposition.ProductLaw.Tilt
open Real
open scoped Classical

def active (s b u : ℝ) := b/(1+s) < exp (-u)

/-- The clipping point `arctanh s` is `-log (b/(1+s))` when
    `b > 0`; no logarithm of zero is needed at `s = 1`. -/
def clip (s b u : ℝ) := if active s b u then u else -log (b/(1+s))

def slope (s v : ℝ) := (s*cosh v - sinh v) / gain s v

variable {s b u : ℝ}

lemma clipping (hs : 0 ≤ s) (hb : 0 < b) (u : ℝ) :
    clip s b u = min u (log ((1+s)/b)) := by
  have p : 0 < b/(1+s) := by positivity
  have e : log ((1+s)/b) = -log (b/(1+s)) := by rw [← log_inv,inv_div]
  rw [e,clip,active,← log_lt_iff_lt_exp p]
  split
  · exact (min_eq_left (by linarith)).symm
  · exact (min_eq_right (by linarith)).symm

lemma clip_bounds (hs : 0 ≤ s) (hb : b ≤ 1) (hu : 0 ≤ u) :
    0 ≤ clip s b u ∧ clip s b u ≤ u := by
  unfold clip
  split
  · exact ⟨hu,le_rfl⟩
  next h =>
    have he := not_lt.mp (show ¬ b/(1+s) < exp (-u) from h)
    have hp := (exp_pos _).trans_le he
    have le : b/(1+s) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    exact ⟨neg_nonneg.mpr (log_nonpos hp.le le),by linarith [(le_log_iff_exp_le hp).mpr he]⟩

lemma inactive (hs : 0 ≤ s) (eq : s^2 = 1-b^2) (h : ¬ active s b u) :
    gain s (clip s b u) = b ∧ slope s (clip s b u) = 0 := by
  have ha := (exp_pos (-u)).trans_le (not_lt.mp (show ¬ b/(1+s) < exp (-u) from h))
  have hb : 0 < b := by
    have e := mul_pos ha (show 0 < 1+s by positivity)
    rwa [div_mul_cancel₀ _ (by positivity : 1+s ≠ 0)] at e
  have hp : 0 < 1+s := by positivity
  have high : exp (clip s b u) = (1+s)/b := by
    rw [clip,ite_eq_right h,exp_neg,exp_log ha,inv_div]
  have low : exp (-(clip s b u)) = b/(1+s) := by rw [exp_neg,high,inv_div]
  have a : major s (clip s b u) = b/2 := by rw [major,low]; field_simp
  have c : minor s (clip s b u) = b/2 := by
    rw [minor,high]
    field_simp
    linarith only [eq]
  have e (v : ℝ) : s*cosh v-sinh v = major s v - minor s v := by
    rw [major,minor,cosh_eq,sinh_eq]; ring
  rw [slope,e,gain_eq,a,c,sub_self,zero_div]
  exact ⟨by ring,rfl⟩

lemma active_strict (eq : s^2 = 1-b^2) (hb : b ≤ 1) (hu : 0 ≤ u) (h : active s b u) : b < 1 := by
  refine lt_of_le_of_ne hb ?_
  rintro rfl
  have hz : s = 0 := by nlinarith only [eq]
  rw [active,hz,add_zero,div_one] at h
  exact h.not_ge (exp_le_one_iff.mpr (neg_nonpos.mpr hu))

lemma zero_bias (u : ℝ) : clip 1 0 u = u ∧ slope 1 u = 1 := by
  have h : active 1 0 u := by rw [active,zero_div]; exact exp_pos _
  have p : 0 < cosh u-sinh u := by rw [cosh_eq,sinh_eq]; linarith [exp_pos (-u)]
  rw [clip,ite_eq_left h,slope,gain,one_mul,one_mul,div_self p.ne']
  exact ⟨rfl,rfl⟩

end PartialComposition.ProductLaw.Tilt
