module

public import FaceFGRescale
public import FaceBrunnSlice

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.NeedleSelection
open MeasureTheory Set Real PlanarBM
variable {A : Region}

lemma marginal_concave (hA : IsCompact A) (hv : Convex ℝ A) {a b : ℝ}
    (he : ∀ t ∈ Icc a b, (fiber A t).Nonempty) : ConcaveOn ℝ (Icc a b) (PlanarBM.length A) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy u v hu hv' huv
  rcases hu.eq_or_lt with hz|hz
  · rw [← hz,zero_add] at huv
    simp [← hz,huv]
  rcases hv'.eq_or_lt with hw|hw
  · rw [← hw,add_zero] at huv
    simp [← hw,huv]
  exact compact_line (fiber_compact hA x) (fiber_compact hA y)
    (fiber_compact hA (u*x+v*y)).measure_lt_top.ne (he x hx) (he y hy) hz hw
    (fun s hs t ht => hv (show (x,s) ∈ A from hs) (show (y,t) ∈ A from ht) hu hv' huv)

lemma marginal_exists (hA : IsCompact A) (hv : Convex ℝ A) (hp : 0 < volume.real A) :
    ∃ a ∈ Prod.fst '' A, ∃ b ∈ Prod.fst '' A, Marginal (PlanarBM.length A) a b := by
  have hn : A.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he] at hp; simp at hp
  obtain ⟨x,hx,hmin⟩ := hA.exists_isMinOn hn continuous_fst.continuousOn
  obtain ⟨y,hy,hmax⟩ := hA.exists_isMaxOn hn continuous_fst.continuousOn
  have outside (t) (ht : t ∉ Icc x.1 y.1) : PlanarBM.length A t = 0 := by
    have he : fiber A t = ∅ := by
      apply eq_empty_of_forall_notMem
      intro s hs
      have h : (t,s) ∈ A := hs
      exact ht ⟨hmin h,hmax h⟩
    simp [PlanarBM.length,he]
  have hm : 0 < ∫ t, PlanarBM.length A t := hp.trans_eq (length_integral hA).2.symm
  have hxy : x.1 < y.1 := by
    have h : x.1 ≤ y.1 := hmin hy
    apply h.lt_of_ne
    intro h₀
    rw [← full_interval h outside,h₀,intervalIntegral.integral_same] at hm
    exact lt_irrefl _ hm
  refine ⟨x.1,mem_image_of_mem _ hx,y.1,mem_image_of_mem _ hy,hxy,fun _ => measureReal_nonneg,
    (length_integral hA).1,hm,outside,marginal_concave hA hv ?_⟩
  intro t ht
  let u := (y.1-t)/(y.1-x.1)
  let v := (t-x.1)/(y.1-x.1)
  have hd := sub_pos.mpr hxy
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr ht.2) hd.le
  have hw : 0 ≤ v := div_nonneg (sub_nonneg.mpr ht.1) hd.le
  have huv : u+v = 1 := by unfold u v; rw [← add_div]; field_simp; ring
  have he : u*x.1+v*y.1 = t := by unfold u v; field_simp; ring
  have h : (u*x.1+v*y.1,u*x.2+v*y.2) ∈ A := hv hx hy hu hw huv
  rw [he] at h
  exact ⟨_,h⟩

lemma marginal_test (hA : IsCompact A) (g : ℝ → ℝ) (hg : Continuous g) :
    (∫ p in A, g p.1) = ∫ t, PlanarBM.length A t*g t := by
  let F := fun p : ℝ × ℝ => g p.1
  have hi : Integrable (A.indicator F) volume := (integrable_indicator_iff hA.measurableSet).mpr
    ((hg.comp continuous_fst).continuousOn.integrableOn_compact hA)
  rw [Measure.volume_eq_prod] at hi
  rw [← integral_indicator hA.measurableSet,Measure.volume_eq_prod,integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with t
  change (∫ s, (fiber A t).indicator (fun _ => g t) s) = _
  rw [integral_indicator (fiber_compact hA t).measurableSet,setIntegral_const,smul_eq_mul]
  rfl

end PachSelection.Orthant.NeedleSelection
