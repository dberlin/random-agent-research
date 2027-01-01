module

public import FaceCutAngular

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Localization
open Real MeasureTheory Set Needle

lemma trig_continuous (a b : ℝ) : Continuous (trig a b) := by unfold trig; fun_prop

lemma trig_translate (a b x y : ℝ) :
    trig a b (y+x) = trig (trig a b x) (b*cos x-a*sin x) y := by
  unfold trig; rw [sin_add,cos_add]; ring

lemma trig_zero {a b x : ℝ} (h : trig a b x = 0) (y : ℝ) :
    trig a b (y+x) = (b*cos x-a*sin x)*sin y := by
  rw [trig_translate,h,trig,zero_mul,zero_add]

def penalty (u x : ℝ) := 4/9-(1/2+skew (u*x))

lemma penalty_continuous (u : ℝ) : Continuous (penalty u) := by
  have h (x : ℝ) : 1+(u*x)^2 ≠ 0 := by positivity
  unfold penalty skew; fun_prop (disch := exact h)

lemma penalty_nonpos {u x : ℝ} (hu : 0 ≤ u) (hx : 0 ≤ x) : penalty u x ≤ 0 := by
  unfold penalty; linarith only [skew_nonneg (mul_nonneg hu hx)]

lemma no_positive {l r u : ℝ} {p f : ℝ → ℝ} (hp : Continuous p) (hf : Continuous f)
    (hl : l < r) (hu : 0 ≤ u) (hn : ∀ t ∈ Icc l r, 0 ≤ p t) (h : ∀ t ∈ Icc l r, f t ≤ 0)
    (he : (∫ x in l..r, p x*f x) = 0) : (∫ x in l..r, p x*penalty u (f x)) ≤ 0 := by
  rw [intervalIntegral.integral_of_le hl.le] at he ⊢
  have hi : IntegrableOn (fun x => -(p x*f x)) (Ioc l r) volume :=
    (hp.mul hf).neg.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hs : 0 ≤ᵐ[volume.restrict (Ioc l r)] fun x => -(p x*f x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx' := Ioc_subset_Icc_self hx
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hn x hx') (h x hx'))
  have hz : (fun x => -(p x*f x)) =ᵐ[volume.restrict (Ioc l r)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hs hi).mp (by rw [integral_neg,he,neg_zero])
  apply integral_nonpos_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc,hz] with x hx hx'
  change -(p x*f x) = 0 at hx'
  rcases mul_eq_zero.mp (neg_eq_zero.mp hx') with e|e
  · rw [e,zero_mul]; exact le_rfl
  rw [e]
  exact mul_nonpos_of_nonneg_of_nonpos (hn _ (Ioc_subset_Icc_self hx)) (penalty_nonpos hu le_rfl)

def SineNeedles : Prop :=
  ∀ α β A B u : ℝ, 0 < α → 0 < β → α+β < π → 0 ≤ u →
    (∀ θ ∈ Icc (-α) β, 0 ≤ trig A B θ) →
    (∫ θ in -α..β, trig A B θ*sin θ) = 0 →
    (∫ θ in -α..β, trig A B θ*penalty u (sin θ)) ≤ 0

lemma sine_signed (law : SineNeedles) {α β A B u : ℝ} (ha : 0 < α) (hb : 0 < β) (he : α+β < π)
    (hn : ∀ θ ∈ Icc (-α) β, 0 ≤ trig A B θ) (hm : (∫ θ in -α..β, trig A B θ*sin θ) = 0) :
    (∫ θ in -α..β, trig A B θ*penalty u (sin θ)) ≤ 0 := by
  rcases le_total 0 u with h|h
  · exact law _ _ _ _ _ ha hb he h hn hm
  have h₁ (x : ℝ) : trig A (-B) x = trig A B (-x) := by rw [trig,trig,cos_neg,sin_neg]; ring
  have h₂ (x : ℝ) (hx : x ∈ Icc (-β) α) : 0 ≤ trig A (-B) x := by
    rw [h₁]; exact hn _ ⟨by linarith only [hx.2],by linarith only [hx.1]⟩
  have h₃ : (∫ x in -β..α, trig A (-B) x*sin x) = 0 := by
    have e : (fun x => trig A (-B) x*sin x) = fun x => -(trig A B (-x)*sin (-x)) := by
      funext x; rw [h₁,sin_neg]; ring
    rw [e,intervalIntegral.integral_neg,intervalIntegral.integral_comp_neg (fun x => trig A B x*sin x),
      neg_neg,hm,neg_zero]
  have hh := law β α A (-B) (-u) hb ha (by linarith only [he]) (neg_nonneg.mpr h) h₂ h₃
  have eq : (fun x => trig A (-B) x*penalty (-u) (sin x)) =
      fun x => trig A B (-x)*penalty u (sin (-x)) := by
    funext x; rw [h₁,sin_neg,penalty,penalty,neg_mul,mul_neg]
  rw [eq,intervalIntegral.integral_comp_neg (fun x => trig A B x*penalty u (sin x)),neg_neg] at hh
  exact hh

lemma integral_shift (l r x : ℝ) (f : ℝ → ℝ) :
    (∫ t in l-x..r-x, f (t+x)) = ∫ t in l..r, f t := by
  rw [intervalIntegral.integral_comp_add_right f x,sub_add_cancel,sub_add_cancel]

lemma at_zero (law : SineNeedles) {l r A B a b u x : ℝ} (hx : x ∈ Ioo l r) (hr : r-l < π)
    (hu : 0 ≤ u) (hn : ∀ θ ∈ Icc l r, 0 ≤ trig A B θ) (hz : trig a b x = 0)
    (hm : (∫ θ in l..r, trig A B θ*trig a b θ) = 0) :
    (∫ θ in l..r, trig A B θ*penalty u (trig a b θ)) ≤ 0 := by
  let p := trig A B x
  let q := B*cos x-A*sin x
  let k := b*cos x-a*sin x
  have hw (y : ℝ) : trig A B (y+x) = trig p q y := trig_translate _ _ _ _
  have hv (y : ℝ) : trig a b (y+x) = k*sin y := trig_zero hz y
  have hh (y : ℝ) (hy : y ∈ Icc (l-x) (r-x)) : 0 ≤ trig p q y := by
    rw [← hw]; exact hn _ ⟨by linarith only [hy.1],by linarith only [hy.2]⟩
  rw [← integral_shift l r x (fun θ => trig A B θ*penalty u (trig a b θ))]
  by_cases hk : k = 0
  · rw [intervalIntegral.integral_of_le (show l-x ≤ r-x by linarith only [hx.1,hx.2])]
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy'
    have hy := Ioc_subset_Icc_self hy'
    rw [hw,hv,hk,zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (hh _ hy) (penalty_nonpos hu le_rfl)
  rw [← integral_shift l r x (fun θ => trig A B θ*trig a b θ)] at hm
  simp only [hw,hv,mul_left_comm (trig p q _) k,intervalIntegral.integral_const_mul] at hm
  have h₀ := (mul_eq_zero.mp hm).resolve_left hk
  have hs := sine_signed (u := u*k) (α := x-l) (β := r-x) (A := p) (B := q) law
    (sub_pos.mpr hx.1) (sub_pos.mpr hx.2) (by linarith only [hr]) (by rw [neg_sub]; exact hh)
    (by rw [neg_sub]; exact h₀)
  rw [neg_sub] at hs
  simpa only [hw,hv,penalty,mul_assoc] using hs

theorem angular_of_sine (law : SineNeedles) : AngularNeedles := by
  intro l r A B a b u hl hr hu hn hm
  by_cases hp : ∀ t ∈ Icc l r, 0 ≤ trig a b t
  · rw [intervalIntegral.integral_of_le hl.le]
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht'
    have ht := Ioc_subset_Icc_self ht'
    exact mul_nonpos_of_nonneg_of_nonpos (hn t ht) (penalty_nonpos hu (hp t ht))
  by_cases hq : ∀ t ∈ Icc l r, trig a b t ≤ 0
  · exact no_positive (trig_continuous A B) (trig_continuous a b) hl hu hn hq hm
  push Not at hp hq
  obtain ⟨x,hx,hx'⟩ := hp
  obtain ⟨y,hy,hy'⟩ := hq
  have hz : ∃ z ∈ Ioo l r, trig a b z = 0 := by
    rcases le_total x y with h|h
    · obtain ⟨z,hz,he⟩ := intermediate_value_Icc h (trig_continuous a b).continuousOn
        (show (0:ℝ) ∈ Icc (trig a b x) (trig a b y) from ⟨hx'.le,hy'.le⟩)
      exact ⟨z,⟨hx.1.trans_lt (hz.1.lt_of_ne (fun e => hx'.ne (e ▸ he))),
        (hz.2.lt_of_ne (fun e => hy'.ne (e ▸ he.symm))).trans_le hy.2⟩,he⟩
    obtain ⟨z,hz,he⟩ := intermediate_value_Icc' h (trig_continuous a b).continuousOn
      (show (0:ℝ) ∈ Icc (trig a b x) (trig a b y) from ⟨hx'.le,hy'.le⟩)
    exact ⟨z,⟨hy.1.trans_lt (hz.1.lt_of_ne (fun e => hy'.ne (e ▸ he.symm))),
      (hz.2.lt_of_ne (fun e => hx'.ne (e ▸ he))).trans_le hx.2⟩,he⟩
  obtain ⟨z,hz,he⟩ := hz
  exact at_zero law hz hr hu hn he hm

end PachSelection.Orthant.Localization
