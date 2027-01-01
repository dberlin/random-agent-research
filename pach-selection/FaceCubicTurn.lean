module

public import FaceCubicAmplitude

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Localization
open Real MeasureTheory Set Needle

variable {l r A B a b u D : ℝ}

lemma cubic_at_zero {x : ℝ} (hx : x ∈ Ioo l r) (hr : r-l < π)
    (hu : 0 ≤ u) (hD : 0 ≤ D) (he : a^2+b^2 ≤ D^2)
    (hn : ∀ θ ∈ Icc l r, 0 ≤ trig A B θ) (hz : trig a b x = 0)
    (hm : (∫ θ in l..r, trig A B θ*trig a b θ) = 0) :
    (∫ θ in l..r, trig A B θ*short (0.017*(u*D)^3) u (trig a b θ)) ≤ 0 := by
  let p := trig A B x
  let q := B*cos x-A*sin x
  let k := b*cos x-a*sin x
  let d := 0.017*(u*D)^3
  have hw (y : ℝ) : trig A B (y+x) = trig p q y := trig_translate _ _ _ _
  have hv (y : ℝ) : trig a b (y+x) = k*sin y := trig_zero hz y
  have hh (y : ℝ) (hy : y ∈ Icc (l-x) (r-x)) : 0 ≤ trig p q y := by
    rw [← hw]; exact hn _ ⟨by linarith only [hy.1],by linarith only [hy.2]⟩
  rw [← integral_shift l r x (fun θ => trig A B θ*short d u (trig a b θ))]
  by_cases hk : k = 0
  · rw [intervalIntegral.integral_of_le (show l-x ≤ r-x by linarith only [hx.1,hx.2])]
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy'
    have hy := Ioc_subset_Icc_self hy'
    rw [hw,hv,hk,zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (hh _ hy) (short_nonpos (by unfold d; positivity) hu le_rfl)
  rw [← integral_shift l r x (fun θ => trig A B θ*trig a b θ)] at hm
  simp only [hw,hv,mul_left_comm (trig p q _) k,intervalIntegral.integral_const_mul] at hm
  have h₀ := (mul_eq_zero.mp hm).resolve_left hk
  have hf : |k| ≤ D := by
    apply le_of_sq_le_sq _ hD
    rw [sq_abs]
    unfold k
    linarith only [congrArg (fun z => (a^2+b^2)*z) (Real.sin_sq_add_cos_sq x),sq_nonneg (a*cos x+b*sin x),he]
  have hb : 0.017*|u*k|^3 ≤ d := by
    rw [abs_mul,abs_of_nonneg hu]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hf hu) 3)
      (by norm_num)
  have hs := signed_sines (α := x-l) (β := r-x) (A := p) (B := q)
    (sub_pos.mpr hx.1) (sub_pos.mpr hx.2) (by linarith only [hr]) hb (by rw [neg_sub]; exact hh)
    (by rw [neg_sub]; exact h₀)
  rw [neg_sub] at hs
  simpa only [hw,hv,short,mul_assoc] using hs

lemma cubic_angular (hl : l < r) (hr : r-l < π) (hu : 0 ≤ u) (hD : 0 ≤ D) (he : a^2+b^2 ≤ D^2)
    (hn : ∀ θ ∈ Icc l r, 0 ≤ trig A B θ)
    (hm : (∫ θ in l..r, trig A B θ*trig a b θ) = 0) :
    (∫ θ in l..r, trig A B θ*short (0.017*(u*D)^3) u (trig a b θ)) ≤ 0 := by
  by_cases hz : ∃ z ∈ Ioo l r, trig a b z = 0
  · obtain ⟨z,hz,hz'⟩ := hz
    exact cubic_at_zero hz hr hu hD he hn hz' hm
  have hsign : (∀ x ∈ Ioo l r, 0 ≤ trig a b x) ∨ (∀ x ∈ Ioo l r, trig a b x ≤ 0) := by
    by_contra! h
    obtain ⟨⟨x,hx,hx'⟩,⟨y,hy,hy'⟩⟩ := h
    rcases le_total x y with h|h
    · obtain ⟨z,hz',he'⟩ := intermediate_value_Icc h (trig_continuous a b).continuousOn
        (show (0:ℝ) ∈ Icc (trig a b x) (trig a b y) from ⟨hx'.le,hy'.le⟩)
      exact hz ⟨z,⟨hx.1.trans_le hz'.1,hz'.2.trans_lt hy.2⟩,he'⟩
    obtain ⟨z,hz',he'⟩ := intermediate_value_Icc' h (trig_continuous a b).continuousOn
      (show (0:ℝ) ∈ Icc (trig a b x) (trig a b y) from ⟨hx'.le,hy'.le⟩)
    exact hz ⟨z,⟨hy.1.trans_le hz'.1,hz'.2.trans_lt hx.2⟩,he'⟩
  rw [intervalIntegral.integral_of_le hl.le,integral_Ioc_eq_integral_Ioo] at hm ⊢
  have hp : 0 ≤ 0.017*(u*D)^3 := by positivity
  rcases hsign with h|h
  · apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact mul_nonpos_of_nonneg_of_nonpos (hn t (Ioo_subset_Icc_self ht)) (short_nonpos hp hu (h t ht))
  have hi : IntegrableOn (fun x => -(trig A B x*trig a b x)) (Ioo l r) volume :=
    ((trig_continuous _ _).mul (trig_continuous _ _)).neg.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hs : 0 ≤ᵐ[volume.restrict (Ioo l r)] fun x => -(trig A B x*trig a b x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hn x (Ioo_subset_Icc_self hx)) (h x hx))
  have h₀ := (integral_eq_zero_iff_of_nonneg_ae hs hi).mp (by rw [integral_neg,hm,neg_zero])
  apply integral_nonpos_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo,h₀] with x hx hx'
  change -(trig A B x*trig a b x) = 0 at hx'
  have h₂ := (mul_eq_zero.mp (neg_eq_zero.mp hx')).resolve_right (fun hh => hz ⟨x,hx,hh⟩)
  rw [h₂,zero_mul]; exact le_rfl

end PachSelection.Orthant.Localization
