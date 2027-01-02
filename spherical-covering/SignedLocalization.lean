module

public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! # Half-line localization for the absolute third moment

On a half-line with balanced quadratic moment we compare the density to
an exponential starting at `max c (-a)`. Subtract a multiple of the
quadratic constraint so the residual has positive roots `a` and `outer a`.
Vary `a` until the two density ratios agree at these roots. Concavity of
the log ratio then gives the required signs, including on the discarded
negative segment. If no crossing occurs, quadratic balance forces equality
with the exponential in the limit. -/
noncomputable section
namespace SphericalCovering.SignedLocalization
open MeasureTheory Real Filter Set
open scoped Topology

def Exponential : Prop := ∀ d ∈ Ico (-1:ℝ) 1,
  let R := 2 / (√(2-d^2)-d)
  IntegrableOn (fun x => (x^2-1)*exp (-R*x)) (Ici d) ∧
  IntegrableOn (fun x => (|x|^3-2.67)*exp (-R*x)) (Ici d) ∧
  (∫ x in Ici d, (x^2-1)*exp (-R*x)) = 0 ∧
  (∫ x in Ici d, (|x|^3-2.67)*exp (-R*x)) ≤ 0

variable {a b c x : ℝ} {f : ℝ → ℝ}

private def rate (d : ℝ) := 2/(√(2-d^2)-d)
private def start (c a : ℝ) := max c (-a)
private def coeff (a : ℝ) := (2.67-a^3)/(1-a^2)
private def u (a : ℝ) := coeff a - a
private def outer (a : ℝ) := (u a + √(u a^2+4*u a*a))/2
private def residual (a x : ℝ) := |x|^3-2.67-coeff a*(x^2-1)
private def ratio (f : ℝ → ℝ) (d x : ℝ) := log (f x) + rate d * x
private def model (d v x : ℝ) := exp v * exp (-rate d*x)

private lemma den (ha : a ∈ Ico (0:ℝ) 1) : 0 < 1-a^2 := by
  nlinarith only [ha.1,ha.2]

private lemma start_mem (hc : c ∈ Ioo (-1:ℝ) 1) (ha : a ∈ Ico (0:ℝ) 1) :
    start c a ∈ Ico (-1:ℝ) 1 :=
  ⟨hc.1.le.trans (le_max_left _ _),max_lt hc.2 (by linarith only [ha.1])⟩

private lemma rate_cont {d : ℝ} (hd : d ∈ Ico (-1:ℝ) 1) : ContinuousAt rate d := by
  have h : d < √(2-d^2) := by
    rcases lt_or_ge d 0 with h|h
    · exact h.trans_le (sqrt_nonneg _)
    exact lt_sqrt_of_sq_lt (by nlinarith only [h,hd.2])
  unfold rate
  fun_prop (disch := exact (sub_pos.mpr h).ne')

private lemma u_gt (ha : a ∈ Ico (0:ℝ) 1) : 1 < u a := by
  rw [u,lt_sub_iff_add_lt,coeff,lt_div_iff₀ (den ha)]
  linarith only [ha.2,sq_nonneg a]

private lemma outer_ge (ha : a ∈ Ico (0:ℝ) 1) : u a ≤ outer a := by
  have hp := (by linarith only [u_gt ha] : 0 < u a)
  have hx := ha.1
  have h : u a ≤ √(u a^2+4*u a*a) := by
    rw [le_sqrt hp.le (by positivity)]
    exact le_add_of_nonneg_right (by positivity)
  unfold outer
  linarith only [h]

private lemma roots (ha : a ∈ Ico (0:ℝ) 1) (x : ℝ) :
    residual a x = (|x|-a)*(|x|-outer a)*(|x|+(outer a-u a)) := by
  have hp := (by linarith only [u_gt ha] : 0 < u a)
  have hx := ha.1
  have hb : outer a^2 - u a*outer a = u a*a := by
    unfold outer
    linarith only [sq_sqrt (by positivity : 0 ≤ u a^2+4*u a*a)]
  have he : coeff a*(1-a^2) = 2.67-a^3 := div_mul_cancel₀ _ (den ha).ne'
  unfold residual
  rw [← sq_abs x]
  unfold u at *
  linarith only [he,congrArg (fun z : ℝ => (|x|-a)*z) hb]

private lemma low (ha : a ∈ Ico (0:ℝ) 1) (hx : |x| ≤ a) : 0 ≤ residual a x := by
  rw [roots ha]
  exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hx)
    (sub_nonpos.mpr ((hx.trans ha.2.le).trans ((u_gt ha).le.trans (outer_ge ha)))))
    (add_nonneg (abs_nonneg _) (sub_nonneg.mpr (outer_ge ha)))

private lemma mid (ha : a ∈ Ico (0:ℝ) 1) (hx : a ≤ |x|) (hb : |x| ≤ outer a) :
    residual a x ≤ 0 := by
  rw [roots ha]
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr hx) (sub_nonpos.mpr hb))
    (add_nonneg (abs_nonneg _) (sub_nonneg.mpr (outer_ge ha)))

private lemma high (ha : a ∈ Ico (0:ℝ) 1) (hx : outer a ≤ x) : 0 ≤ residual a x := by
  have h := hx.trans (le_abs_self x)
  rw [roots ha]
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr ((ha.2.le.trans (u_gt ha).le).trans
    ((outer_ge ha).trans h))) (sub_nonneg.mpr h))
    (add_nonneg (abs_nonneg _) (sub_nonneg.mpr (outer_ge ha)))

private lemma ratio_concave (hl : ConcaveOn ℝ univ (fun x => log (f x))) (d : ℝ) :
    ConcaveOn ℝ univ (ratio f d) := by
  refine ⟨convex_univ,fun x hx y hy u v hu hv he => ?_⟩
  have h := hl.2 hx hy hu hv he
  simp only [smul_eq_mul,ratio] at h ⊢
  linarith only [h]

private lemma below {g : ℝ → ℝ} (h : ConcaveOn ℝ univ g) (hx : x < a) (hab : a < b)
    (he : g a ≤ g b) : g x ≤ g a := by
  have hm := h.slope_anti_adjacent (mem_univ _) (mem_univ _) hx hab
  have h' := (div_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hab.le)).trans hm
  rw [le_div_iff₀ (sub_pos.mpr hx),zero_mul] at h'
  exact sub_nonneg.mp h'

private lemma above {g : ℝ → ℝ} (h : ConcaveOn ℝ univ g) (hab : a < b) (hx : b < x)
    (he : g b ≤ g a) : g x ≤ g b := by
  have hm := h.slope_anti_adjacent (mem_univ _) (mem_univ _) hab hx
  have h' := hm.trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) (sub_nonneg.mpr hab.le))
  rw [div_le_iff₀ (sub_pos.mpr hx),zero_mul] at h'
  exact sub_nonpos.mp h'

private lemma between {g : ℝ → ℝ} {v : ℝ} (h : ConcaveOn ℝ univ g) (hx : a ≤ x)
    (hx' : x ≤ b) (ha : v ≤ g a) (hb : v ≤ g b) : v ≤ g x := by
  rcases hx.eq_or_lt with rfl|h₁
  · exact ha
  rcases hx'.eq_or_lt with rfl|h₂
  · exact hb
  by_contra! he
  exact (not_lt_of_ge (h.slope_anti_adjacent (mem_univ _) (mem_univ _) h₁ h₂))
    ((div_neg_of_neg_of_pos (sub_neg.mpr (he.trans_le ha)) (sub_pos.mpr h₁)).trans
      (div_pos (sub_pos.mpr (he.trans_le hb)) (sub_pos.mpr h₂)))

private lemma compare (hp : ∀ x, 0 < f x) (d v x : ℝ) :
    (f x ≤ model d v x ↔ ratio f d x ≤ v) ∧ (model d v x ≤ f x ↔ v ≤ ratio f d x) := by
  rw [model,← exp_add,← log_le_iff_le_exp (hp x),← le_log_iff_exp_le (hp x),ratio]
  constructor <;> constructor <;> intro h <;> linarith only [h]

private lemma calibrated (H : Exponential) {d : ℝ} (hd : d ∈ Ico (-1:ℝ) 1) (v : ℝ) :
    IntegrableOn (fun x => (x^2-1)*model d v x) (Ici d) ∧
    IntegrableOn (fun x => (|x|^3-2.67)*model d v x) (Ici d) ∧
    (∫ x in Ici d, (x^2-1)*model d v x) = 0 ∧
    (∫ x in Ici d, (|x|^3-2.67)*model d v x) ≤ 0 := by
  obtain ⟨hi,hj,he,hp⟩ := H d hd
  simp only [model,rate,mul_left_comm _ (exp v),integral_const_mul]
  exact ⟨Integrable.const_mul hi _,Integrable.const_mul hj _,by rw [he,mul_zero],
    mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le hp⟩

private lemma residual_integral {d : ℝ}
    (h2 : IntegrableOn (fun x => (x^2-1)*f x) (Ici d))
    (h3 : IntegrableOn (fun x => (|x|^3-2.67)*f x) (Ici d))
    (he : (∫ x in Ici d, (x^2-1)*f x) = 0) (a : ℝ) :
    IntegrableOn (fun x => residual a x*f x) (Ici d) ∧
    (∫ x in Ici d, residual a x*f x) = (∫ x in Ici d, (|x|^3-2.67)*f x) := by
  simp only [residual,sub_mul _ (coeff a*_),(mul_assoc (coeff a))]
  exact ⟨Integrable.sub h3 (Integrable.const_mul h2 _),by
    rw [integral_sub h3 (Integrable.const_mul h2 _),integral_const_mul,he,mul_zero,sub_zero]⟩

private lemma signs (hc : c ∈ Ioo (-1:ℝ) 1) (hp : ∀ x, 0 < f x)
    (hl : ConcaveOn ℝ univ (fun x => log (f x))) (ha : a ∈ Ico (max c 0) 1)
    (hs : ratio f (start c a) (outer a) ≤ ratio f (start c a) a)
    (he : a = max c 0 ∨ ratio f (start c a) a ≤ ratio f (start c a) (outer a))
    (x : ℝ) (hx : c ≤ x) :
    residual a x*f x ≤ (Ici (start c a)).indicator
      (fun y => residual a y*model (start c a) (ratio f (start c a) (outer a)) y) x := by
  have h0 : a ∈ Ico (0:ℝ) 1 := ⟨(le_max_right _ _).trans ha.1,ha.2⟩
  have hb := (u_gt h0).trans_le (outer_ge h0)
  have hab := ha.2.trans hb
  have hg := ratio_concave hl (start c a)
  by_cases hx' : x ∈ Ici (start c a)
  · rw [indicator_of_mem hx']
    have hx₀ : -a ≤ x := (le_max_right c (-a)).trans hx'
    rcases lt_or_ge x a with h|h
    · have h' : ratio f (start c a) a ≤ ratio f (start c a) (outer a) := by
        rcases he with he|he
        · exfalso
          have : x < max c 0 := h.trans_eq he
          rcases lt_max_iff.mp this with hc'|hz
          · exact hc'.not_ge hx
          have : a = 0 := he.trans (max_eq_right (hx.trans hz.le))
          linarith
        exact he
      exact mul_le_mul_of_nonneg_left ((compare hp _ _ _).1.mpr ((below hg h hab h').trans h'))
        (low h0 (abs_le.mpr ⟨hx₀,h.le⟩))
    rcases le_or_gt x (outer a) with h'|h'
    · have ha' := h0.1.trans h
      exact mul_le_mul_of_nonpos_left ((compare hp _ _ _).2.mpr (between hg h h' hs le_rfl))
        (mid h0 (h.trans (le_abs_self _)) (by rwa [abs_of_nonneg ha']))
    exact mul_le_mul_of_nonneg_left ((compare hp _ _ _).1.mpr (above hg hab h' hs)) (high h0 h'.le)
  rw [indicator_of_notMem hx']
  have hx₀ : x < -a := lt_of_not_ge fun h => hx' (max_le hx h)
  have hx₁ : x < 0 := by linarith only [hx₀,h0.1]
  have hmid : residual a x ≤ 0 := by
    apply mid h0 <;> rw [abs_of_neg hx₁] <;> linarith only [hx₀,hx,hc.1,hb]
  exact mul_nonpos_of_nonpos_of_nonneg hmid (hp _).le

private lemma crossing (H : Exponential) (hc : c ∈ Ioo (-1:ℝ) 1) (hp : ∀ x, 0 < f x)
    (hl : ConcaveOn ℝ univ (fun x => log (f x)))
    (h2 : IntegrableOn (fun x => (x^2-1)*f x) (Ici c))
    (h3 : IntegrableOn (fun x => (|x|^3-2.67)*f x) (Ici c))
    (he : (∫ x in Ici c, (x^2-1)*f x) = 0) (ha : a ∈ Ico (max c 0) 1)
    (hs : ratio f (start c a) (outer a) ≤ ratio f (start c a) a)
    (hr : a = max c 0 ∨ ratio f (start c a) a ≤ ratio f (start c a) (outer a)) :
    (∫ x in Ici c, (|x|^3-2.67)*f x) ≤ 0 := by
  have hd := start_mem hc (a := a) ⟨(le_max_right _ _).trans ha.1,ha.2⟩
  obtain ⟨hm,hn,hq,hu⟩ := calibrated H hd (ratio f (start c a) (outer a))
  obtain ⟨hi,hi'⟩ := residual_integral h2 h3 he a
  obtain ⟨hj,hj'⟩ := residual_integral hm hn hq a
  have ht := integral_mono_ae hi ((integrable_indicator_iff measurableSet_Ici).mpr hj).integrableOn
    ((ae_restrict_mem measurableSet_Ici).mono (signs hc hp hl ha hs hr))
  rw [hi',setIntegral_indicator measurableSet_Ici,
    inter_eq_right.mpr (Ici_subset_Ici.mpr (show c ≤ start c a from le_max_left _ _)),hj'] at ht
  exact ht.trans hu

private lemma outer_cont (ha : a ∈ Ico (0:ℝ) 1) : ContinuousAt outer a := by
  have h : ContinuousAt u a := by
    unfold u coeff
    fun_prop (disch := exact (den ha).ne')
  unfold outer
  fun_prop

private lemma ratio_cont (hf : Continuous f) (hp : ∀ x, 0 < f x) (d : ℝ) :
    Continuous (ratio f d) := (hf.log fun x => (hp x).ne').add (continuous_const.mul continuous_id')

private lemma eventually_outer (x : ℝ) : ∀ᶠ a in 𝓝[<] (1:ℝ), x ≤ outer a := by
  have h : Continuous (fun a : ℝ => 2.67-a^3-(x+a)*(1-a^2)) := by fun_prop
  have he := (h.continuousAt (x := 1)).eventually (lt_mem_nhds (by norm_num :
    0 < 2.67-(1:ℝ)^3-(x+1)*(1-1^2)))
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin,
    (lt_mem_nhds (zero_lt_one' ℝ)).filter_mono nhdsWithin_le_nhds] with a ha h₁ h₀
  have hm : a ∈ Ico (0:ℝ) 1 := ⟨le_of_lt h₀,h₁⟩
  apply le_trans _ (outer_ge hm)
  rw [u,le_sub_iff_add_le,coeff,le_div_iff₀ (den hm)]
  exact (sub_pos.mp ha).le

/-- In the absence of a crossing the limiting comparison has the sign of
`x-1`. Near `a=1` the exponential starts at `c`, and its rate is fixed. -/
private lemma no_crossing (hc : c ∈ Ioo (-1:ℝ) 1) (hf : Continuous f)
    (hp : ∀ x, 0 < f x) (hl : ConcaveOn ℝ univ (fun x => log (f x)))
    (hn : ∀ a ∈ Ico (max c 0) 1, ratio f (start c a) a ≤ ratio f (start c a) (outer a))
    (x : ℝ) : (x < 1 → ratio f c x ≤ ratio f c 1) ∧ (1 < x → ratio f c 1 ≤ ratio f c x) := by
  have ht : Tendsto (ratio f c) (𝓝[<] (1:ℝ)) (𝓝 (ratio f c 1)) :=
    (ratio_cont hf hp c).continuousAt.continuousWithinAt
  have ha : ∀ᶠ a in 𝓝[<] (1:ℝ), a < 1 ∧ 1 < outer a ∧ ratio f c a ≤ ratio f c (outer a) := by
    have hm : max (max c 0) (-c) < 1 := max_lt (max_lt hc.2 zero_lt_one) (by linarith only [hc.1])
    filter_upwards [self_mem_nhdsWithin,(lt_mem_nhds hm).filter_mono nhdsWithin_le_nhds]
      with a ha h
    have h₁ : max c 0 ≤ a := (le_max_left _ _).trans (le_of_lt h)
    have h₂ : a ∈ Ico (0:ℝ) 1 := ⟨(le_max_right _ _).trans h₁,ha⟩
    refine ⟨ha,(u_gt h₂).trans_le (outer_ge h₂),?_⟩
    have hs : start c a = c := max_eq_left (neg_le.mp ((le_max_right _ _).trans (le_of_lt h)))
    simpa only [hs] using hn a ⟨h₁,ha⟩
  have hg := ratio_concave hl c
  constructor
  · intro hx
    apply ge_of_tendsto ht
    filter_upwards [ha,(lt_mem_nhds hx).filter_mono nhdsWithin_le_nhds] with a h hx'
    exact below hg hx' (h.1.trans h.2.1) h.2.2
  intro hx
  apply le_of_tendsto ht
  filter_upwards [ha,eventually_outer x] with a h h'
  exact between hg (h.1.trans hx).le h' le_rfl h.2.2

private lemma rigidity (H : Exponential) (hc : c ∈ Ioo (-1:ℝ) 1) (hf : Continuous f)
    (hp : ∀ x, 0 < f x) (hl : ConcaveOn ℝ univ (fun x => log (f x)))
    (h2 : IntegrableOn (fun x => (x^2-1)*f x) (Ici c))
    (he : (∫ x in Ici c, (x^2-1)*f x) = 0)
    (hn : ∀ a ∈ Ico (max c 0) 1, ratio f (start c a) a ≤ ratio f (start c a) (outer a)) :
    (∫ x in Ici c, (|x|^3-2.67)*f x) ≤ 0 := by
  let v := ratio f c 1
  have hm := calibrated H (show c ∈ Ico (-1:ℝ) 1 from ⟨hc.1.le,hc.2⟩) v
  let F := fun x => (x^2-1)*f x - (x^2-1)*model c v x
  have hi : IntegrableOn F (Ici c) := Integrable.sub h2 hm.1
  have hz : ∀ᵐ x ∂volume.restrict (Ici c), 0 ≤ F x := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    have h := no_crossing hc hf hp hl hn x
    have hx' : -1 < x := hc.1.trans_le hx
    rw [show F x = _ from rfl,sub_nonneg]
    rcases lt_trichotomy x 1 with h₁|rfl|h₁
    · exact mul_le_mul_of_nonpos_left ((compare hp c v x).1.mpr (h.1 h₁))
        (by nlinarith only [h₁,hx'])
    · simp
    exact mul_le_mul_of_nonneg_left ((compare hp c v x).2.mpr (h.2 h₁))
      (by nlinarith only [h₁])
  have heq := (integral_eq_zero_iff_of_nonneg_ae hz hi).mp (by
    unfold F
    rw [integral_sub h2 hm.1,he,hm.2.2.1,sub_zero])
  refine le_trans (le_of_eq (integral_congr_ae ?_)) hm.2.2.2
  filter_upwards [heq,ae_restrict_mem measurableSet_Ici,
    ae_restrict_of_ae (Measure.ae_ne volume (1:ℝ))] with x hx hx' h₁
  have h₂ : -1 < x := hc.1.trans_le hx'
  have h₃ : x^2-1 ≠ 0 := by
    rw [sub_ne_zero]
    intro h
    exact h₁ (by nlinarith only [h,h₂])
  exact congrArg (fun y => (|x|^3-2.67)*y) (mul_left_cancel₀ h₃ (sub_eq_zero.mp hx))

/-- Localization to a single calibrated exponential. The quadratic moment
is balanced on this half-line, but its mass is not required to be one. -/
theorem half (H : Exponential) {f : ℝ → ℝ} {c : ℝ} (hc : c ∈ Ioo (-1:ℝ) 1)
    (hf : Continuous f) (hp : ∀ x, 0 < f x) (hl : ConcaveOn ℝ univ (fun x => log (f x)))
    (h2 : IntegrableOn (fun x => (x^2-1)*f x) (Ici c))
    (h3 : IntegrableOn (fun x => (|x|^3-2.67)*f x) (Ici c))
    (he : (∫ x in Ici c, (x^2-1)*f x) = 0) :
    (∫ x in Ici c, (|x|^3-2.67)*f x) ≤ 0 := by
  let l := max c 0
  let F := fun a => ratio f (start c a) (outer a) - ratio f (start c a) a
  have h₀ : l < 1 := max_lt hc.2 zero_lt_one
  by_cases h : F l ≤ 0
  · exact crossing H hc hp hl h2 h3 he ⟨le_rfl,h₀⟩ (sub_nonpos.mp h) (Or.inl rfl)
  by_cases h' : ∀ a ∈ Ico l 1, 0 ≤ F a
  · exact rigidity H hc hf hp hl h2 he (fun a ha => sub_nonneg.mp (h' a ha))
  push Not at h'
  obtain ⟨b,hb,hb'⟩ := h'
  have hF : ContinuousOn F (Icc l b) := by
    intro a ha
    have ha' : a ∈ Ico (0:ℝ) 1 :=
      ⟨(le_max_right _ _).trans ha.1,ha.2.trans_lt hb.2⟩
    have hh := outer_cont ha'
    have hs : ContinuousAt (fun a => rate (start c a)) a :=
      (rate_cont (start_mem hc ha')).comp (by unfold start; fun_prop)
    have hg := hf.log (fun x => (hp x).ne')
    exact ((hg.continuousAt.comp hh |>.add (hs.mul hh)).sub
      (hg.continuousAt.add (hs.mul continuousAt_id))).continuousWithinAt
  obtain ⟨a,ha,hz⟩ := intermediate_value_Icc' hb.1 hF
    (show 0 ∈ Icc (F b) (F l) from ⟨hb'.le,(not_le.mp h).le⟩)
  have heq := sub_eq_zero.mp hz
  exact crossing H hc hp hl h2 h3 he ⟨ha.1,ha.2.trans_lt hb.2⟩ heq.le (Or.inr heq.ge)

end SphericalCovering.SignedLocalization
end
