module

public import PachCommonFactor
public import FaceNeedleRatio
public import PlackettEnvelope

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.ChiThree
open Real Set MeasureTheory ProbabilityTheory Spherical Filter
open scoped Topology

def normal (x : ℝ) := gaussianPDFReal 0 1 x

lemma normal_eq (x : ℝ) : normal x = (√(2*π))⁻¹*exp (-(x^2)/2) := by
  simp [normal,gaussianPDFReal]

lemma normal_cont : Continuous normal := by
  simp_rw [show normal = fun x => (√(2*π))⁻¹*exp (-(x^2)/2) from funext normal_eq]
  fun_prop

lemma normal_int : Integrable normal volume := integrable_gaussianPDFReal _ _

lemma cdf_mass (x : ℝ) : success x = ∫ t in Ioi (-x), normal t := by
  rw [success,Measure.real,standard,gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (fun t => gaussianPDFReal_nonneg 0 1 t))]
  rfl

lemma split_tail {x y : ℝ} (h : x ≤ y) :
    (∫ t in Ioi x, normal t) = (∫ t in x..y, normal t)+(∫ t in Ioi y, normal t) := by
  have he : Ioi x = Ioc x y ∪ Ioi y := by
    ext t; simp only [mem_Ioi,mem_union,mem_Ioc]
    exact ⟨fun ht => (le_or_gt t y).imp_left (fun hh => ⟨ht,hh⟩),
      fun ht => ht.elim And.left (h.trans_lt ·)⟩
  have hd : Disjoint (Ioc x y) (Ioi y) := Set.disjoint_left.mpr fun _ ht ht' => ht.2.not_gt ht'
  rw [he,intervalIntegral.integral_of_le h,setIntegral_union hd measurableSet_Ioi
    normal_int.integrableOn normal_int.integrableOn]

lemma cdf_formula (x : ℝ) : success x = 1/2+∫ t in (0:ℝ)..x, normal t := by
  have hh : success (-x) = success 0-(∫ t in (0:ℝ)..x, normal t) := by
    rw [cdf_mass,cdf_mass,neg_neg,neg_zero]
    rcases le_total 0 x with h|h
    · rw [split_tail h]; ring
    rw [split_tail h,intervalIntegral.integral_symm x 0]; ring
  rw [success_symm,success_zero] at hh
  linarith only [hh]

lemma cdf_deriv (x : ℝ) : HasDerivAt success (normal x) x := by
  have hh := intervalIntegral.integral_hasDerivAt_right (normal_cont.intervalIntegrable 0 x)
    normal_cont.stronglyMeasurable.stronglyMeasurableAtFilter normal_cont.continuousAt
  rw [show success = (fun y => 1/2+∫ t in (0:ℝ)..y, normal t) from funext cdf_formula]
  exact hh.const_add (1/2)

lemma cdf_cont : Continuous success := continuous_iff_continuousAt.mpr fun x => (cdf_deriv x).continuousAt

lemma cdf_le (x : ℝ) : success x ≤ 1 := by
  have h := success_pos (-x); rw [success_symm] at h; linarith only [h]

end PachSelection.Orthant.ChiThree
