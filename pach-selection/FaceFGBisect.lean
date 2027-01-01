module

public import FaceFGRotate

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.NeedleSelection
open MeasureTheory Set Filter Real
open scoped Topology RealInnerProductSpace
variable {K : Set Plane} (B : Body K)

lemma cut_add (z : Plane) (f : Test) (θ : ℝ) :
    cut B z f θ+cut B z f (θ+π) = ∫ x in B.domain, f x := by
  have hi : IntegrableOn f B.domain volume := f.continuous.continuousOn.integrableOn_compact B.compact
  unfold cut
  rw [← integral_add (hi.indicator (half_closed z θ).measurableSet)
    (hi.indicator (half_closed z (θ+π)).measurableSet)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (side_ae z θ)] with x hx
  rcases hx.lt_or_gt with h|h
  · have h' : x ∈ half z (θ+π) := by
      change 0 ≤ side z (θ+π) x; rw [side_flip]; exact neg_nonneg.mpr h.le
    rw [indicator_of_notMem (show x ∉ half z θ from h.not_ge),indicator_of_mem h',zero_add]
  have h' : x ∉ half z (θ+π) := by
    change ¬0 ≤ side z (θ+π) x; rw [side_flip]; exact (neg_neg_of_pos h).not_ge
  rw [indicator_of_mem (show x ∈ half z θ from h.le),indicator_of_notMem h',add_zero]

lemma cut_balanced (z : Plane) (f : Test) :
    ∃ θ, cut B z f θ = cut B z f (θ+π) := by
  let g := cut B z f
  let c := (∫ x in B.domain, f x)/2
  have he : g 0+g π = 2*c := by
    have hh := cut_add B z f 0
    rw [zero_add] at hh
    unfold g c; linarith only [hh]
  have hc : c ∈ uIcc (g 0) (g π) := by
    rcases le_total (g 0) (g π) with h|h
    · rw [uIcc_of_le h]; constructor <;> linarith only [he,h]
    rw [uIcc_of_ge h]; constructor <;> linarith only [he,h]
  obtain ⟨θ,_,hθ⟩ := intermediate_value_uIcc (f := g) (a := (0:ℝ)) (b := π)
    (cut_cont B z f).continuousOn hc
  refine ⟨θ,?_⟩
  unfold g c at hθ
  linarith only [hθ,cut_add B z f θ]

lemma Body.interior_point : (interior B.domain).Nonempty := by
  by_contra hn
  have hs : B.domain ⊆ frontier B.domain := by
    rw [frontier,not_nonempty_iff_eq_empty.mp hn,sdiff_empty]; exact subset_closure
  have hh := measure_mono_null hs (B.convex.addHaar_frontier volume)
  have hp := B.pos
  rw [Measure.real,hh,ENNReal.toReal_zero] at hp
  exact lt_irrefl _ hp

lemma strict_half {z : Plane} (hz : z ∈ interior B.domain) (θ : ℝ) :
    (interior B.domain ∩ {x | 0 < side z θ x}).Nonempty := by
  have hc : Continuous (fun t : ℝ => z+t • pole θ) := by fun_prop
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, z+t • pole θ ∈ interior B.domain :=
    hc.continuousWithinAt.tendsto.eventually (isOpen_interior.eventually_mem (by simpa using hz))
  obtain ⟨t,ht,ht'⟩ := (he.and self_mem_nhdsWithin).exists
  refine ⟨_,ht,?_⟩
  change 0 < ⟪pole θ,z+t • pole θ-z⟫
  rw [add_sub_cancel_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
  exact mul_pos ht' (pow_pos (norm_pos_iff.mpr (pole_ne θ)) _)

lemma half_pos {z : Plane} (hz : z ∈ interior B.domain) (θ : ℝ) :
    0 < volume.real (B.domain ∩ half z θ) := by
  have ho : IsOpen (interior B.domain ∩ {x | 0 < side z θ x}) :=
    isOpen_interior.inter (isOpen_lt continuous_const (side z θ).continuous)
  have hm := ho.measure_pos volume (strict_half B hz θ)
  have hs : interior B.domain ∩ {x | 0 < side z θ x} ⊆ B.domain ∩ half z θ :=
    fun x h => ⟨interior_subset h.1,(show 0 < side z θ x from h.2).le⟩
  exact ENNReal.toReal_pos (hm.trans_le (measure_mono hs)).ne'
    (B.compact.inter_right (half_closed z θ)).measure_lt_top.ne

def piece {z : Plane} (hz : z ∈ interior B.domain) (θ : ℝ) : Body K where
  domain := B.domain ∩ half z θ
  compact := B.compact.inter_right (half_closed z θ)
  convex := B.convex.inter (half_convex z θ)
  inside := inter_subset_left.trans B.inside
  pos := half_pos B hz θ

end PachSelection.Orthant.NeedleSelection
