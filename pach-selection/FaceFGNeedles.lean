module

public import FaceFGSegment

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.NeedleSelection
open MeasureTheory Set Real

variable {K : Set Plane}

def needles (K : Set Plane) : Set Law :=
  {p | ∃ x ∈ K, ∃ y ∈ K, ∃ w ∈ normalized, p = segmentLaw w x y}

lemma needles_compact (hk : IsCompact K) : IsCompact (needles K) := by
  have := isCompact_iff_compactSpace.mp hk
  have := isCompact_iff_compactSpace.mp compact_normalized
  let F := fun u : ↥K × ↥K × ↥normalized => segmentLaw u.2.2.val u.1.val u.2.1.val
  have hf : Continuous F := by
    apply continuous_pi
    intro g
    apply continuous_profile_integral (w := fun u : ↥K × ↥K × ↥normalized => u.2.2.val)
      (F := fun p => g (path p.1.1.val p.1.2.1.val p.2)) (by fun_prop)
    unfold path; fun_prop
  have he : needles K = range F := by
    ext p
    constructor
    · rintro ⟨x,hx,y,hy,w,hw,rfl⟩; exact ⟨(⟨_,hx⟩,⟨_,hy⟩,⟨_,hw⟩),rfl⟩
    rintro ⟨u,rfl⟩
    exact ⟨_,u.1.property,_,u.2.1.property,_,u.2.2.property,rfl⟩
  rw [he]; exact isCompact_range hf

lemma positive_extreme (hk : IsCompact K) (hv : Convex ℝ K) (hp : 0 < volume.real K)
    (f g : Test) (hf : 0 ≤ ∫ x in K, f x) (hg : 0 < ∫ x in K, g x) :
    ∃ x ∈ K, ∃ y ∈ K, ∃ w ∈ normalized, segmentLaw w x y ∈ (feasible (needles K) f).extremePoints ℝ ∧
      0 < segmentLaw w x y g := by
  obtain ⟨x,hx,y,hy,w,hw,hf',hg'⟩ := concave_segment hk hv hp f g hf
  have hh : segmentLaw w x y ∈ needles K := ⟨x,hx,y,hy,w,hw,rfl⟩
  obtain ⟨p,he,hg''⟩ := extreme_max (needles_compact hk) f g hh hf'
  obtain ⟨a,ha,b,hb,v,hv',h⟩ := he.1.1
  subst p
  exact ⟨a,ha,b,hb,v,hv',he,(div_pos hg hp).trans_le (hg'.trans hg'')⟩

lemma segment_opposite {f g : Test} (ha : ∀ x, 0 ≤ f x → g x ≤ 0) {x y : Plane}
    {w : Profile} (hw : w ∈ normalized) (hf : 0 ≤ segmentLaw w x y f) (hg : 0 < segmentLaw w x y g) :
    (∃ t ∈ Ioo (0:ℝ) 1, f (path x y t) < 0) ∧ (∃ t ∈ Ioo (0:ℝ) 1, 0 < f (path x y t)) := by
  have hn : ∃ t ∈ Ioo (0:ℝ) 1, f (path x y t) < 0 := by
    by_contra! h
    apply hg.not_ge
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact mul_nonpos_of_nonneg_of_nonpos (w.property.1 t).1 (ha _ (h t ht))
  refine ⟨hn,?_⟩
  obtain ⟨t,ht,ht'⟩ := hn
  by_contra! h
  let F := fun s => max 0 (-f (path x y s))
  have hc : Continuous F := by unfold F path; fun_prop
  have hp := integralProfile_pos hw hc (fun _ => le_max_left _ _) ht ((neg_pos.mpr ht').trans_le (le_max_right _ _))
  have he : integralProfile w F = -segmentLaw w x y f := by
    unfold segmentLaw integralProfile
    rw [← integral_neg]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    change w.val s*max 0 (-f (path x y s)) = -(w.val s*f (path x y s))
    rw [max_eq_right (neg_nonneg.mpr (h s hs)),mul_neg]
  exact (neg_nonpos.mpr hf).not_gt (hp.trans_eq he)

end PachSelection.Orthant.NeedleSelection
