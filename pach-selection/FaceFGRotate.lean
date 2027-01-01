module

public import FaceFGFamily

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.NeedleSelection
open MeasureTheory Set Filter Real
open scoped Topology RealInnerProductSpace

def pole (θ : ℝ) : Plane := WithLp.toLp 2 ![cos θ,sin θ]

lemma pole_ne (θ : ℝ) : pole θ ≠ 0 := by
  intro he
  have h₁ : cos θ = 0 := congrArg (fun p : Plane => p 0) he
  have h₂ : sin θ = 0 := congrArg (fun p : Plane => p 1) he
  have h := sin_sq_add_cos_sq θ
  rw [h₁,h₂] at h; norm_num at h

lemma pole_cont : Continuous pole := by
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.continuous.comp ?_
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_cos
  exact continuous_sin

lemma pole_flip (θ : ℝ) : pole (θ+π) = -pole θ := by
  ext i; fin_cases i <;> simp [pole]

def side (z : Plane) (θ : ℝ) : Test := ⟨fun x => ⟪pole θ,x-z⟫,by fun_prop⟩

def half (z : Plane) (θ : ℝ) := {x : Plane | 0 ≤ side z θ x}

lemma side_flip (z : Plane) (θ : ℝ) (x : Plane) : side z (θ+π) x = -side z θ x := by
  change ⟪pole (θ+π),x-z⟫ = -⟪pole θ,x-z⟫
  rw [pole_flip,inner_neg_left]

lemma half_closed (z : Plane) (θ : ℝ) : IsClosed (half z θ) :=
  isClosed_le continuous_const (side z θ).continuous

lemma half_convex (z : Plane) (θ : ℝ) : Convex ℝ (half z θ) := by
  intro x hx y hy a b ha hb hab
  change 0 ≤ ⟪pole θ,x-z⟫ at hx
  change 0 ≤ ⟪pole θ,y-z⟫ at hy
  change 0 ≤ ⟪pole θ,a • x+b • y-z⟫
  have he : a • x+b • y-z = a • (x-z)+b • (y-z) := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hab,one_smul]
  rw [he,inner_add_right,real_inner_smul_right,real_inner_smul_right]
  exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

lemma side_ae (z : Plane) (θ : ℝ) : ∀ᵐ x ∂volume, side z θ x ≠ 0 := by
  let L := (innerSL ℝ (pole θ)).toLinearMap
  have hn : LinearMap.ker L ≠ ⊤ := by
    intro he
    have hz : pole θ ∈ LinearMap.ker L := by rw [he]; exact Submodule.mem_top
    exact pole_ne θ (inner_self_eq_zero.mp (show ⟪pole θ,pole θ⟫ = 0 from hz))
  rw [ae_iff]
  simp only [not_not]
  have he : {x | side z θ x = 0} = (fun x => x + (-z)) ⁻¹' (LinearMap.ker L : Set Plane) := by
    ext x; change ⟪pole θ,x-z⟫ = 0 ↔ ⟪pole θ,x+(-z)⟫ = 0
    rw [sub_eq_add_neg]
  rw [he,measure_preimage_add_right,Measure.addHaar_submodule volume _ hn]

variable {K : Set Plane} (B : Body K)

def cut (z : Plane) (f : Test) (θ : ℝ) := ∫ x in B.domain, (half z θ).indicator f x

lemma cut_cont (z : Plane) (f : Test) : Continuous (cut B z f) := by
  refine continuous_iff_continuousAt.mpr fun θ => ?_
  have hi : IntegrableOn f B.domain volume := f.continuous.continuousOn.integrableOn_compact B.compact
  unfold ContinuousAt cut
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖)
    (.of_forall fun t => (f.continuous.measurable.indicator (half_closed z t).measurableSet).aestronglyMeasurable)
    (.of_forall fun t => .of_forall fun x => ?_) hi.norm ?_
  · by_cases hx : x ∈ half z t
    · rw [indicator_of_mem hx]
    rw [indicator_of_notMem hx,norm_zero]; exact norm_nonneg _
  filter_upwards [ae_restrict_of_ae (side_ae z θ)] with x hx
  have hc : Continuous (fun t => side z t x) := pole_cont.inner continuous_const
  apply tendsto_const_nhds.congr'
  rcases hx.lt_or_gt with h|h
  · filter_upwards [hc.continuousAt.eventually (Iio_mem_nhds h)] with t ht
    rw [indicator_of_notMem (show x ∉ half z θ from h.not_ge),
      indicator_of_notMem (show x ∉ half z t from (show side z t x < 0 from ht).not_ge)]
  filter_upwards [hc.continuousAt.eventually (Ioi_mem_nhds h)] with t ht
  rw [indicator_of_mem (show x ∈ half z θ from h.le),
    indicator_of_mem (show x ∈ half z t from (show 0 < side z t x from ht).le)]

end PachSelection.Orthant.NeedleSelection
