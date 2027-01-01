module

public import FaceCutTriple
public import FaceCutObservable

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Localization
open ApexSection PolarComparison Spherical MeasureTheory Set WithLp Real ChiThree
open FacetSimplex hiding total
open scoped RealInnerProductSpace
variable {ι : Type} {I : Finset ι} {r : ι → ThreeVec}

lemma self_dot (x : Space) : x.ofLp ⬝ᵥ x.ofLp = ‖x‖^2 := by
  rw [← real_inner_self_eq_norm_sq,EuclideanSpace.inner_eq_star_dotProduct,star_trivial]

lemma radial_integrable : Integrable (fun x : Space => exp (-(‖x‖^2)/2)) volume := by
  have h := (PiLp.volume_preserving_ofLp (Fin 3)).integrable_comp_of_integrable
    (Flux.radial (κ := Fin 3) (show (0:ℝ) < 1/2 by norm_num))
  refine h.congr (.of_forall fun x => ?_)
  change exp (-(1/2)*(x.ofLp ⬝ᵥ x.ofLp)) = _
  rw [self_dot]; congr 1; ring

variable (T : TripleChart I r)

lemma TripleChart.test_integrable {f : Space → ℝ} (hf : Measurable f) {K : ℝ} (hb : ∀ x, ‖f x‖ ≤ K) :
    Integrable ((T.cone : Set Space).indicator (fun x => exp (-(‖x‖^2)/2)*f x)) volume :=
  (radial_integrable.mul_bdd hf.aestronglyMeasurable (.of_forall hb)).indicator T.measurable

lemma TripleChart.masked_volume (hr : ∀ i ∈ I, r i ⬝ᵥ r i = 1) {f : Space → ℝ}
    (hf : Measurable f) :
    (∫ x, f (toLp 2 x)*mask I r x ∂iid (Fin 3)) = (√(2*π))⁻¹^3*
      (∫ x, (T.cone : Set Space).indicator (fun y => exp (-(‖y‖^2)/2)*f y) x) := by
  rw [integral_congr_ae (T.mask_ae hr f),integral_iid,Fintype.card_fin]
  congr 1
  let g := fun x : ThreeVec => (T.cone : Set Space).indicator f (toLp 2 x)*exp (-(x ⬝ᵥ x)/2)
  let H := (T.cone : Set Space).indicator (fun y => exp (-(‖y‖^2)/2)*f y)
  have he (y : Space) : g y.ofLp = H y := by
    unfold g H
    rw [toLp_ofLp,self_dot]
    by_cases h : y ∈ T.cone
    · rw [indicator_of_mem h,indicator_of_mem h,mul_comm]
    rw [indicator_of_notMem h,indicator_of_notMem h,zero_mul]
  have hg : Measurable g := by
    exact ((hf.indicator T.measurable).comp (by fun_prop : Measurable (fun x : ThreeVec => toLp 2 x))).mul
      (by unfold dotProduct; fun_prop)
  have hp := PiLp.volume_preserving_ofLp (Fin 3)
  have hh := integral_map hp.measurable.aemeasurable (hg.aestronglyMeasurable (μ := Measure.map _ volume))
  rw [hp.map_eq] at hh
  exact hh.trans (integral_congr_ae (.of_forall he))

def cutScale := (√(2*π))⁻¹^3*total

lemma cutScale_pos : 0 < cutScale := mul_pos (by positivity) total_pos

lemma TripleChart.test (hr : ∀ i ∈ I, r i ⬝ᵥ r i = 1) {f : Space → ℝ} (hf : Measurable f)
    {K : ℝ} (hb : ∀ x, ‖f x‖ ≤ K) (p : Plane → ℝ)
    (he : ∀ y, (∫ t in Ioi (0:ℝ), shell t*f ((t/radius y) • tip T.e y)) = total*p y) :
    (∫ x, f (toLp 2 x)*mask I r x ∂iid (Fin 3)) =
      cutScale*(∫ y in simplex (shape T.L), weight y*p y) := by
  rw [T.masked_volume hr hf,observable T.chart f hf hb (T.test_integrable hf hb),cutScale,mul_assoc]
  apply congrArg ((√(2*π))⁻¹^3 * ·)
  rw [← integral_const_mul]
  apply setIntegral_congr_fun (shape_compact _).measurableSet
  intro y _
  exact (congrArg (weight y * ·) (he y)).trans (mul_left_comm (weight y) total (p y))

end PachSelection.Orthant.Localization
