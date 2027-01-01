module

public import FaceFGTent

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.NeedleSelection
open Set Filter Real MeasureTheory

/-- A marginal with a compact interval as support, without requiring
continuity of its density at the endpoints. -/
structure Marginal (f : ℝ → ℝ) (a b : ℝ) : Prop where
  span : a < b
  nonnegative : ∀ x, 0 ≤ f x
  integrable : Integrable f volume
  mass : 0 < ∫ x, f x
  outside : ∀ x, x ∉ Icc a b → f x = 0
  concave : ConcaveOn ℝ (Icc a b) f

variable {f : ℝ → ℝ} {a b : ℝ}

def rescaled (f : ℝ → ℝ) (a b t : ℝ) := (b-a)*f (a+(b-a)*t)/(∫ x, f x)

lemma full_interval {g : ℝ → ℝ} (hab : a ≤ b) (hz : ∀ x, x ∉ Icc a b → g x = 0) :
    (∫ t in a..b, g t) = ∫ t, g t := by
  have he : (Icc a b).indicator g = g := by
    funext x
    by_cases hx : x ∈ Icc a b
    · exact indicator_of_mem hx _
    rw [indicator_of_notMem hx,hz x hx]
  rw [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc,← integral_indicator measurableSet_Icc,he]

lemma rescaled_integral (g : ℝ → ℝ) (hab : a ≤ b) (hz : ∀ x, x ∉ Icc a b → f x = 0) :
    (∫ t in Ioo (0:ℝ) 1, rescaled f a b t*g (a+(b-a)*t)) = (∫ x, f x*g x)/(∫ x, f x) := by
  have he (t : ℝ) : rescaled f a b t*g (a+(b-a)*t) =
      (b-a)*(f (a+(b-a)*t)*g (a+(b-a)*t))/(∫ x, f x) := by unfold rescaled; ring
  simp_rw [he]
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_div,intervalIntegral.integral_const_mul,← smul_eq_mul,
    intervalIntegral.smul_integral_comp_add_mul (fun x => f x*g x),mul_zero,add_zero,mul_one,
    show a+(b-a) = b by ring,full_interval hab (fun x hx => by rw [hz x hx,zero_mul])]

lemma rescale_mem (hab : a ≤ b) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : a+(b-a)*t ∈ Icc a b := by
  have hd := sub_nonneg.mpr hab
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg hd ht.1)
  linarith only [mul_le_of_le_one_right hd ht.2]

lemma Marginal.profile (h : Marginal f a b) : rescaled f a b ∈ profiles := by
  have hp := h.mass
  have hd := sub_pos.mpr h.span
  have hout (t : ℝ) (ht : t ∉ Icc (0:ℝ) 1) : rescaled f a b t = 0 := by
    have he : a+(b-a)*t ∉ Icc a b := by
      intro hx
      apply ht
      exact ⟨nonneg_of_mul_nonneg_right (by linarith only [hx.1] : 0 ≤ (b-a)*t) hd,
        le_of_mul_le_mul_left (by linarith only [hx.2] : (b-a)*t ≤ (b-a)*1) hd⟩
    rw [rescaled,h.outside _ he,mul_zero,zero_div]
  refine ⟨fun t => ?_,hout,convex_Icc _ _,?_⟩
  · by_cases ht : t ∈ Icc (0:ℝ) 1
    · have ht' := tent_height h.concave h.integrable h.nonnegative _ (rescale_mem h.span.le t ht)
      rw [full_interval h.span.le h.outside] at ht'
      exact ⟨div_nonneg (mul_nonneg hd.le (h.nonnegative _)) hp.le,(div_le_iff₀ hp).mpr ht'⟩
    rw [hout t ht]; exact ⟨le_rfl,by norm_num⟩
  intro x hx y hy u v hu hv huv
  have he := h.concave.2 (rescale_mem h.span.le x hx) (rescale_mem h.span.le y hy) hu hv huv
  simp only [smul_eq_mul] at he ⊢
  have hx' : a+(b-a)*(u*x+v*y) = u*(a+(b-a)*x)+v*(a+(b-a)*y) := by
    linarith only [congrArg (· * a) huv]
  unfold rescaled
  rw [hx']
  convert div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he hd.le) hp.le using 1
  ring

lemma Marginal.unit_profile (h : Marginal f a b) : (⟨_,h.profile⟩ : Profile) ∈ normalized := by
  change (∫ t in Ioo (0:ℝ) 1, rescaled f a b t*1) = 1
  have he := rescaled_integral (fun _ => 1) h.span.le h.outside
  simpa only [mul_one,div_self h.mass.ne'] using he

end PachSelection.Orthant.NeedleSelection
