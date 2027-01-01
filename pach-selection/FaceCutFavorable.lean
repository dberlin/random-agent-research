module

public import FaceCutOrientation

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Localization
open Set Real MeasureTheory Needle

lemma split_arc (a b : ℝ) {f : ℝ → ℝ} (h : Continuous f) :
    (∫ t in -a..b, f t) = (∫ t in (0:ℝ)..a, f (-t)) + ∫ t in (0:ℝ)..b, f t := by
  rw [intervalIntegral.integral_comp_neg f,neg_zero,
    intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable _ _) (h.intervalIntegrable _ _)]

lemma increasing_sine {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hxy : x ≤ y) (he : x+y < π) :
    sin x ≤ sin y := by
  rcases hx.eq_or_lt with hz|hz
  · rw [← hz,sin_zero]; exact (sin_pos_of_pos_of_lt_pi hy (by linarith only [hx,he])).le
  rcases hxy.eq_or_lt with h|h
  · rw [h]
  exact (sin_order hz hy he h).le

variable {α β A B u : ℝ}

def short (b u x : ℝ) := -b-skew (u*x)

lemma short_cont (b u : ℝ) : Continuous (short b u) := by
  unfold short skew; fun_prop (disch := intros; positivity)

lemma short_nonpos {b u x : ℝ} (hb : 0 ≤ b) (hu : 0 ≤ u) (hx : 0 ≤ x) : short b u x ≤ 0 :=
  sub_nonpos.mpr ((neg_nonpos.mpr hb).trans (skew_nonneg (mul_nonneg hu hx)))

lemma Centered.favorable_short (w : Centered α β A B) (ha : 0 < A) (hb : 0 ≤ B) (hu : 0 ≤ u)
    {b : ℝ} (hb' : 0 ≤ b) :
    (∫ t in -α..β, trig A B t*short b u (sin t)) ≤ 0 := by
  let k := skew (u*sin β)/sin β
  let g := fun x : ℝ => skew (u*x)-k*x
  let f := fun t => trig A B t*g (sin t)
  have horder := w.favorable_order ha hb
  have hg : Continuous g := by unfold g skew; fun_prop (disch := intros; positivity)
  have hf : Continuous f := (trig_continuous _ _).mul (hg.comp continuous_sin)
  have hodd (x : ℝ) : g (-x) = -g x := by unfold g; rw [mul_neg,skew_odd]; ring
  have h₁ (t : ℝ) (ht : t ∈ Icc (0:ℝ) β) : 0 ≤ g (sin t) := by
    rcases ht.1.eq_or_lt with h|h
    · rw [← h,sin_zero]; simp [g,skew_zero]
    have hs := sin_pos_of_pos_of_lt_pi h (by linarith only [ht.2,w.left,w.width])
    have hs' := increasing_sine h.le w.right ht.2 (by linarith only [ht.2,w.width,horder])
    exact sub_nonneg.mpr ((le_div_iff₀ hs).mp (skew_scaled hu hs hs'))
  have h₂ (t : ℝ) (ht : t ∈ Icc β α) : g (sin t) ≤ 0 := by
    have hs := sin_pos_of_pos_of_lt_pi (w.right.trans_le ht.1) (by linarith only [ht.2,w.right,w.width])
    have hs' := increasing_sine w.right.le (w.right.trans_le ht.1) ht.1 (by linarith only [ht.2,w.width])
    exact sub_nonpos.mpr ((div_le_iff₀ hs).mp (skew_scaled hu w.sines.2 hs'))
  have hc : 0 ≤ ∫ t in (0:ℝ)..β, f (-t)+f t := by
    apply intervalIntegral.integral_nonneg w.right.le
    intro t ht
    have hs := sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith only [ht.2,w.width,w.left])
    unfold f trig
    rw [cos_neg,sin_neg,hodd]
    linarith only [mul_nonneg (mul_nonneg hb hs) (h₁ t ht)]
  have ht : 0 ≤ ∫ t in β..α, f (-t) := by
    apply intervalIntegral.integral_nonneg horder
    intro t ht
    unfold f
    rw [sin_neg,hodd]
    exact mul_nonneg (w.pos _ ⟨by linarith only [ht.2],by linarith only [ht.1,w.right]⟩)
      (neg_nonneg.mpr (h₂ t ht))
  have hneg : Continuous (fun t => f (-t)) := hf.comp continuous_neg
  rw [intervalIntegral.integral_add (hneg.intervalIntegrable _ _) (hf.intervalIntegrable _ _)] at hc
  have hp : 0 ≤ ∫ t in -α..β, f t := by
    rw [split_arc α β hf,← intervalIntegral.integral_add_adjacent_intervals
      (hneg.intervalIntegrable 0 β) (hneg.intervalIntegrable β α)]
    linarith only [ht,hc]
  let m := fun t => trig A B t*sin t
  let z := fun t => trig A B t*short b u (sin t)
  have hm : Continuous m := (trig_continuous _ _).mul continuous_sin
  have hz : Continuous z := (trig_continuous _ _).mul ((short_cont _ _).comp continuous_sin)
  have hfinal : (∫ t in -α..β, z t+f t+k*m t) ≤ 0 := by
    rw [intervalIntegral.integral_of_le (show -α ≤ β by linarith only [w.left,w.right])]
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht'
    have ht := Ioc_subset_Icc_self ht'
    change z t+f t+k*m t ≤ (0:ℝ)
    unfold z f m g short
    linarith only [mul_nonneg hb' (w.pos t ht)]
  have hz' : Continuous (fun t => z t+f t) := hz.add hf
  have hm' : Continuous (fun t => k*m t) := continuous_const.mul hm
  rw [intervalIntegral.integral_add (hz'.intervalIntegrable _ _)
      (hm'.intervalIntegrable _ _),
    intervalIntegral.integral_add (hz.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at hfinal
  have he : (∫ t in -α..β, m t) = 0 := w.mean
  rw [he,mul_zero,add_zero] at hfinal
  exact le_trans (le_add_of_nonneg_right hp) hfinal

lemma Centered.favorable (w : Centered α β A B) (ha : 0 < A) (hb : 0 ≤ B) (hu : 0 ≤ u) :
    (∫ t in -α..β, trig A B t*penalty u (sin t)) ≤ 0 := by
  have he : penalty u = short (1/18) u := by funext x; unfold penalty short; ring
  rw [he]; exact w.favorable_short ha hb hu (by norm_num)

end PachSelection.Orthant.Localization
