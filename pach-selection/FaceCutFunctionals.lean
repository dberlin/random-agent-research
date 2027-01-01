module

public import FaceCutTest

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Localization
open ApexSection PolarComparison Spherical MeasureTheory Set WithLp Real ChiThree
open FacetSimplex hiding total
open scoped RealInnerProductSpace
variable {ι : Type} {I : Finset ι} {r : ι → ThreeVec}

variable (T : TripleChart I r)

def TripleChart.axis (v : Space) : Plane →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ({
    toFun := fun y => ⟪v,embed T.e y⟫
    map_add' := fun a b => by rw [embed_add,inner_add_right]
    map_smul' := fun a b => by simp [embed_smul,real_inner_smul_right]
  } : Plane →ₗ[ℝ] ℝ)

lemma TripleChart.normalized (v : Space) (y : Plane) (t : ℝ) :
    ⟪v,(t/radius y) • tip T.e y⟫ = t*coordinate (T.axis v) ⟪v,T.z⟫ y := by
  rw [real_inner_smul_right,tip,inner_add_right,coordinate]
  change (t/radius y)*(⟪v,T.z⟫+⟪v,embed T.e y⟫) = t*((⟪v,embed T.e y⟫+⟪v,T.z⟫)/radius y)
  ring

lemma TripleChart.pair_test (hr : ∀ i ∈ I, r i ⬝ᵥ r i = 1) (v : Space) :
    v.ofLp ⬝ᵥ cutCentroid I r = cutScale*(∫ y in simplex (shape T.L), moment (T.axis v) ⟪v,T.z⟫ y) := by
  let f := fun x : Space => ⟪v,x⟫/‖x‖
  have hm : Measurable f := by unfold f; fun_prop
  have hb (x) : ‖f x‖ ≤ ‖v‖ := by
    by_cases h : x = 0
    · simp [f,h]
    unfold f
    rw [norm_div,Real.norm_eq_abs (‖x‖),abs_of_nonneg (norm_nonneg _)]
    exact (div_le_iff₀ (norm_pos_iff.mpr h)).mpr (norm_inner_le_norm _ _)
  have he (y) : (∫ t in Ioi (0:ℝ), shell t*f ((t/radius y) • tip T.e y)) =
      total*coordinate (T.axis v) ⟪v,T.z⟫ y := by
    rw [← shell_total,← integral_mul_const]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have hp : 0 < t := ht
    have hy := radius_pos y
    change shell t*(⟪v,(t/radius y) • tip T.e y⟫/‖(t/radius y) • tip T.e y‖) =
      shell t*coordinate (T.axis v) ⟪v,T.z⟫ y
    rw [T.normalized,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hp hy),tip_norm T.e T.chart.unit,
      div_mul_cancel₀ _ hy.ne',mul_div_cancel_left₀ _ hp.ne']
  rw [centroid_pair]
  refine Eq.trans ?_ (T.test hr hm hb _ he)
  apply integral_congr_ae
  filter_upwards with x
  have hh : radius3 x = ‖(toLp 2 x : Space)‖ := by
    rw [radius3,show x ⬝ᵥ x = _ from self_dot (toLp 2 x),sqrt_sq (norm_nonneg _)]
  rw [pair_integrand,hh,mul_comm,show v.ofLp ⬝ᵥ x = ⟪v,toLp 2 x⟫ from dot_inner v.ofLp (toLp 2 x)]

lemma TripleChart.threshold_test (hr : ∀ i ∈ I, r i ⬝ᵥ r i = 1) (v : Space) (u d : ℝ) :
    (∫ x, (d-success (u*(v.ofLp ⬝ᵥ x)))*mask I r x ∂iid (Fin 3)) =
      cutScale*(∫ y in simplex (shape T.L), weight y*(d-(1/2+Needle.skew (u*coordinate (T.axis v) ⟪v,T.z⟫ y)))) := by
  let f := fun x : Space => d-success (u*⟪v,x⟫)
  have hm : Measurable f := (measurable_const.sub (cdf_cont.measurable.comp (by fun_prop)))
  have hb (x) : ‖f x‖ ≤ |d|+1 := by
    rw [Real.norm_eq_abs,abs_le]; unfold f
    constructor <;> linarith only [neg_abs_le d,le_abs_self d,success_pos (u*⟪v,x⟫),cdf_le (u*⟪v,x⟫)]
  let p := fun y => d-(1/2+Needle.skew (u*coordinate (T.axis v) ⟪v,T.z⟫ y))
  have he (y) : (∫ t in Ioi (0:ℝ), shell t*f ((t/radius y) • tip T.e y)) = total*p y := by
    let a := u*coordinate (T.axis v) ⟪v,T.z⟫ y
    have hh (t : ℝ) : shell t*f ((t/radius y) • tip T.e y) =
        shell t*d-shell t*success (a*t) := by
      unfold f a
      rw [T.normalized,← mul_sub,mul_left_comm u t,mul_comm t]
    simp_rw [hh]
    rw [integral_sub (shell_int.mul_const _).integrableOn (profile_int a).integrableOn,
      integral_mul_const,shell_total]
    change total*d-ChiThree.profile a = _
    rw [ChiThree.profile_eq]
    unfold p a; ring
  refine Eq.trans ?_ (T.test hr hm hb p he)
  apply integral_congr_ae
  filter_upwards with x
  rw [show v.ofLp ⬝ᵥ x = ⟪v,toLp 2 x⟫ from dot_inner v.ofLp (toLp 2 x)]

lemma TripleChart.noise_test (hr : ∀ i ∈ I, r i ⬝ᵥ r i = 1) (v : Space) (u : ℝ) :
    (∫ x, (4/9-success (u*(v.ofLp ⬝ᵥ x)))*mask I r x ∂iid (Fin 3)) =
      cutScale*(∫ y in simplex (shape T.L), loss (T.axis v) ⟪v,T.z⟫ u y) :=
  T.threshold_test hr v u (4/9)

lemma TripleChart.axis_bound (v : Space) (y : Plane) : |coordinate (T.axis v) ⟪v,T.z⟫ y| ≤ ‖v‖ := by
  have hh : ‖⟪v,(1/radius y) • tip T.e y⟫‖ ≤ ‖v‖ * ‖(1/radius y) • tip T.e y‖ :=
    norm_inner_le_norm _ _
  have hp := radius_pos y
  rw [T.normalized,one_mul,Real.norm_eq_abs,norm_smul,Real.norm_eq_abs,
    abs_of_pos (div_pos one_pos hp),tip_norm T.e T.chart.unit,div_mul_cancel₀ _ hp.ne',mul_one] at hh
  exact hh

end PachSelection.Orthant.Localization
