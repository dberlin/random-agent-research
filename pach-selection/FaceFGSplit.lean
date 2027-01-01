module

public import FaceFGBisect

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.NeedleSelection
open MeasureTheory Set Real
variable {K : Set Plane} (B : Body K) {z : Plane}

lemma piece_law (hz : z ∈ interior B.domain) (θ : ℝ) (g : Test) :
    (piece B hz θ).law g = cut B z g θ/volume.real (piece B hz θ).domain := by
  rw [Body.law,cut,setIntegral_indicator (half_closed z θ).measurableSet]; rfl

lemma piece_mass (hz : z ∈ interior B.domain) (θ : ℝ) :
    volume.real (piece B hz θ).domain+volume.real (piece B hz (θ+π)).domain = volume.real B.domain := by
  have h := cut_add B z (1 : Test) θ
  simp only [cut,setIntegral_indicator (half_closed _ _).measurableSet,ContinuousMap.one_apply,
    setIntegral_const,smul_eq_mul,mul_one] at h
  exact h

lemma piece_strict (hz : z ∈ interior B.domain) (θ : ℝ) : 0 < (piece B hz θ).law (side z θ) := by
  let U := (piece B hz θ).domain
  have hi : IntegrableOn (side z θ) U volume :=
    (side z θ).continuous.continuousOn.integrableOn_compact (piece B hz θ).compact
  have hn : 0 ≤ᵐ[volume.restrict U] (side z θ) := by
    filter_upwards [ae_restrict_mem (piece B hz θ).compact.measurableSet] with x hx
    exact hx.2
  apply div_pos _ (piece B hz θ).pos
  apply (setIntegral_pos_iff_support_of_nonneg_ae hn hi).mpr
  have ho : IsOpen (interior B.domain ∩ {x | 0 < side z θ x}) :=
    isOpen_interior.inter (isOpen_lt continuous_const (side z θ).continuous)
  refine (ho.measure_pos volume (strict_half B hz θ)).trans_le (measure_mono ?_)
  intro x hx
  have hh : 0 < side z θ x := hx.2
  exact ⟨hh.ne',interior_subset hx.1,hh.le⟩

lemma piece_other (hz : z ∈ interior B.domain) (θ : ℝ) : (piece B hz (θ+π)).law (side z θ) ≤ 0 := by
  apply div_nonpos_of_nonpos_of_nonneg _ (piece B hz (θ+π)).pos.le
  apply integral_nonpos_of_ae
  filter_upwards [ae_restrict_mem (piece B hz (θ+π)).compact.measurableSet] with x hx
  have hh : 0 ≤ side z (θ+π) x := hx.2
  rw [side_flip] at hh
  exact neg_nonneg.mp hh

/-- Cutting through an arbitrary interior point bisects the signed
constraint. Both conditional laws are feasible, and a linear observable
strictly separates them. Thus only genuinely singular limits remain. -/
theorem Body.not_extreme (f : Test) : B.law ∉ (feasible (family K) f).extremePoints ℝ := by
  intro hp
  obtain ⟨z,hz⟩ := B.interior_point
  obtain ⟨θ,he⟩ := cut_balanced B z f
  let U := piece B hz θ
  let V := piece B hz (θ+π)
  have hf : 0 ≤ ∫ x in B.domain, f x := by
    have hh : 0 ≤ (∫ x in B.domain, f x)/volume.real B.domain := hp.1.2
    rwa [le_div_iff₀ B.pos,zero_mul] at hh
  have ht : 0 ≤ cut B z f θ := by linarith only [cut_add B z f θ,hf,he]
  have hU : 0 ≤ U.law f := by unfold U; rw [piece_law]; exact div_nonneg ht U.pos.le
  have hV : 0 ≤ V.law f := by unfold V; rw [piece_law,← he]; exact div_nonneg ht V.pos.le
  have hsum : volume.real U.domain/volume.real B.domain+volume.real V.domain/volume.real B.domain = 1 := by
    rw [← add_div,show volume.real U.domain+volume.real V.domain = _ from piece_mass B hz θ,div_self B.pos.ne']
  have havg (g : Test) : volume.real U.domain/volume.real B.domain*U.law g+
      volume.real V.domain/volume.real B.domain*V.law g = B.law g := by
    have hu : U.law g = cut B z g θ/volume.real U.domain := piece_law B hz θ g
    have hv : V.law g = cut B z g (θ+π)/volume.real V.domain := piece_law B hz (θ+π) g
    rw [hu,hv,Body.law,← cut_add B z g θ]
    have hn := U.pos.ne'
    have hn' := V.pos.ne'
    have hn'' := B.pos.ne'
    field_simp
  have hh := split_impossible hp U.mem V.mem hU hV (div_pos U.pos B.pos) (div_pos V.pos B.pos)
    hsum havg (side z θ)
  exact (piece_strict B hz θ).not_ge (hh.trans_le (piece_other B hz θ))

end PachSelection.Orthant.NeedleSelection
