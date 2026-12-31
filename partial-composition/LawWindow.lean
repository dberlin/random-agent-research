module

public import ProductLawConverse

@[expose] public section
noncomputable section
namespace PartialComposition.ProductLaw.Cosine
open MeasureTheory Real

def window (x : ℝ) := cos (π * min |x| (1/2))

lemma window_cont : Continuous window := by unfold window; fun_prop

lemma even (x : ℝ) : window (-x) = window x := by simp only [window,abs_neg]

private lemma cosine_abs (x : ℝ) : cos (π*|x|) = cos (π*x) := by
  rcases le_total x 0 with h|h
  · rw [abs_of_nonpos h,mul_neg,cos_neg]
  · rw [abs_of_nonneg h]

lemma inside {x : ℝ} (h : |x| ≤ 1/2) : window x = cos (π*x) := by
  rw [window,min_eq_left h,cosine_abs]

lemma outside {x : ℝ} (h : 1/2 ≤ |x|) : window x = 0 := by
  rw [window,min_eq_right h,← mul_div_assoc,mul_one,cos_pi_div_two]

lemma bounds (x : ℝ) : 0 ≤ window x ∧ window x ≤ 1 := by
  refine ⟨cos_nonneg_of_mem_Icc ⟨?_,?_⟩,cos_le_one _⟩
  · exact le_trans (neg_nonpos.mpr (by positivity)) (mul_nonneg pi_pos.le (by positivity))
  · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) pi_pos.le).trans_eq (by ring)

lemma window_int : Integrable window := by
  apply window_cont.integrable_of_hasCompactSupport
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(1/2:ℝ)) (b := 1/2)) ?_
  intro x hx
  exact abs_le.mp (le_of_not_gt fun h => hx (outside h.le))

private lemma major {x : ℝ} (h : |x| ≤ 1+1/2) : cos (π*x) ≤ window x := by
  rcases le_total |x| (1/2) with le|le
  · exact (inside le).ge
  rw [outside le,← cosine_abs]
  exact cos_nonpos_of_pi_div_two_le_of_le
    (by linarith only [mul_le_mul_of_nonneg_left le pi_pos.le])
    (by linarith only [mul_le_mul_of_nonneg_left h pi_pos.le])

def pair (t x : ℝ) := window x * window (t-x)
def corr (t : ℝ) := ∫ x, pair t x

lemma pair_cont (t : ℝ) : Continuous (pair t) :=
  window_cont.mul (window_cont.comp (continuous_const.sub continuous_id))

lemma pair_int (t : ℝ) : Integrable (pair t) := by
  refine window_int.mono' (pair_cont t).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [pair,Real.norm_of_nonneg (mul_nonneg (bounds _).1 (bounds _).1)]
  exact mul_le_of_le_one_right (bounds _).1 (bounds _).2

lemma corr_pos : 0 < corr 0 :=
  integral_pos_of_integrable_nonneg_ne_zero (pair_cont 0) (pair_int 0)
    (fun _ => mul_nonneg (bounds _).1 (bounds _).1) (x := 0) (by norm_num [pair,window])

lemma vanishes {t : ℝ} (h : 1 < |t|) : corr t = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards with x
  change pair t x = 0
  unfold pair
  rcases le_total (1/2) |x| with hx|hx
  · rw [outside hx,zero_mul]
  · have : 1/2 ≤ |t-x| := by linarith only [h,hx,abs_sub_abs_le_abs_sub t x]
    rw [outside this,mul_zero]

private lemma paired {t : ℝ} (ht : |t| ≤ 1) (x : ℝ) :
    2*cos (π*t) * pair 0 x ≤ pair t x + pair t (-x) := by
  simp only [pair,zero_sub,even,sub_neg_eq_add]
  rcases le_total (1/2) |x| with hx|hx
  · simp [outside hx]
  have lo := major ((abs_sub t x).trans (add_le_add ht hx))
  have hi := major ((abs_add_le t x).trans (add_le_add ht hx))
  rw [mul_sub,cos_sub] at lo
  rw [mul_add,cos_add] at hi
  have h := mul_le_mul_of_nonneg_left (add_le_add lo hi) (bounds x).1
  rw [inside hx] at h ⊢
  linarith only [h]

/-- Central second differences of the autocorrelation are no larger
    than those of a cosine of frequency π, at every scale up to one. -/
theorem corr_lower {t : ℝ} (ht : |t| ≤ 1) : cos (π*t)*corr 0 ≤ corr t := by
  have h := integral_mono ((pair_int 0).const_mul (2*cos (π*t)))
    ((pair_int t).add ((pair_int t).comp_neg)) (paired ht)
  simp only [Pi.add_apply] at h
  rw [integral_const_mul,integral_add (pair_int t) ((pair_int t).comp_neg),
    integral_neg_eq_self] at h
  unfold corr
  linarith only [h]

end PartialComposition.ProductLaw.Cosine
