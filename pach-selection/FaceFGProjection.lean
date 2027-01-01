module

public import FaceFGMarginal
public import FaceFGFamily

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.NeedleSelection
open Set MeasureTheory Real PlanarBM

abbrev Axis := Plane ≃L[ℝ] ℝ × ℝ

def axisTest (e : Axis) (g : C(ℝ,ℝ)) : Test := ⟨fun x => g (e x).1,g.continuous.comp e.continuous.fst⟩

def axisLaw (w : Profile) (a b : ℝ) (g : C(ℝ,ℝ)) := integralProfile w (fun t => g (a+(b-a)*t))

variable {K : Set Plane}

theorem Body.axis_law (B : Body K) (e : Axis) (he : MeasurePreserving e volume volume) :
    ∃ a ∈ Prod.fst '' (e '' K), ∃ b ∈ Prod.fst '' (e '' K), ∃ w ∈ normalized,
      ∀ g : C(ℝ,ℝ), B.law (axisTest e g) = axisLaw w a b g := by
  let A := e '' B.domain
  have ha : IsCompact A := B.compact.image e.continuous
  have hv : Convex ℝ A := B.convex.linear_image e.toLinearEquiv.toLinearMap
  have hm : volume.real A = volume.real B.domain := by
    have h := he.measureReal_preimage ha.measurableSet.nullMeasurableSet
    unfold A at h ⊢; rw [preimage_image_eq _ e.injective] at h; exact h.symm
  obtain ⟨a,ha',b,hb',h⟩ := marginal_exists ha hv (B.pos.trans_eq hm.symm)
  have hs : Prod.fst '' A ⊆ Prod.fst '' (e '' K) := image_mono (image_mono B.inside)
  refine ⟨a,hs ha',b,hs hb',_,h.unit_profile,fun g => ?_⟩
  have hg := he.setIntegral_image_emb e.toHomeomorph.measurableEmbedding (fun p => g p.1) B.domain
  change (∫ p in A, g p.1) = ∫ x in B.domain, axisTest e g x at hg
  change (∫ x in B.domain, axisTest e g x)/volume.real B.domain =
    ∫ t in Ioo (0:ℝ) 1, rescaled (PlanarBM.length A) a b t*g (a+(b-a)*t)
  rw [← hg,marginal_test ha g g.continuous,rescaled_integral _ h.span.le h.outside,(length_integral ha).2,hm]

theorem axis_law_limit (hk : IsCompact K) {p : Law} (hp : p ∈ family K) (e : Axis)
    (he : MeasurePreserving e volume volume) :
    ∃ a ∈ Prod.fst '' (e '' K), ∃ b ∈ Prod.fst '' (e '' K), ∃ w ∈ normalized,
      ∀ g : C(ℝ,ℝ), p (axisTest e g) = axisLaw w a b g := by
  let D := Prod.fst '' (e '' K)
  have := isCompact_iff_compactSpace.mp (show IsCompact D from (hk.image e.continuous).image continuous_fst)
  have := isCompact_iff_compactSpace.mp compact_normalized
  let F := fun x : ↥D × ↥D × ↥normalized => axisLaw x.2.2.val x.1.val x.2.1.val
  have hc : Continuous F := by
    apply continuous_pi
    intro g
    apply continuous_profile_integral (w := fun x : ↥D × ↥D × ↥normalized => x.2.2.val)
      (F := fun y => g (y.1.1.val+(y.1.2.1.val-y.1.1.val)*y.2)) (by fun_prop)
    fun_prop
  let P := fun q : Law => fun g : C(ℝ,ℝ) => q (axisTest e g)
  have hc' : Continuous P := continuous_pi fun g => continuous_apply _
  have hsub : range (Body.law (K := K)) ⊆ P ⁻¹' range F := by
    rintro _ ⟨B,rfl⟩
    obtain ⟨a,ha,b,hb,w,hw,h⟩ := B.axis_law e he
    exact ⟨(⟨a,ha⟩,⟨b,hb⟩,⟨w,hw⟩),funext fun g => (h g).symm⟩
  obtain ⟨x,hx⟩ := closure_minimal hsub ((isCompact_range hc).isClosed.preimage hc') hp
  exact ⟨_,x.1.property,_,x.2.1.property,_,x.2.2.property,fun g => congrFun hx.symm g⟩

end PachSelection.Orthant.NeedleSelection
