module

public import ApexGapConvex
public import ApexGapSort
import all ApexProfileReduction

@[expose] public section
noncomputable section
namespace PachSelection.ApexGap
open MeasureTheory Real Finset ApexSlope.Bary ApexProfile Matrix
open scoped Classical

variable {m k : ℕ}

def derivative (x : Chart (m+1)) : Chart (m+1) →L[ℝ] Chart (m+1) :=
  (diagonal (exponent x)).toLin'.toContinuousLinearMap

theorem exponent_hasDeriv (x : Chart (m+1)) : HasFDerivAt exponent (derivative x) x := by
  have h : derivative x = ContinuousLinearMap.pi (fun i : Fin (m+1) =>
      exp (x i) • (ContinuousLinearMap.proj i : Chart (m+1) →L[ℝ] ℝ)) := by
    ext v i
    change ((diagonal (exponent x)).toLin' v) i = exp (x i) * v i
    rw [toLin'_apply,mulVec_diagonal]
    rfl
  rw [h]
  exact hasFDerivAt_pi.mpr fun i => (hasFDerivAt_apply i x).exp

theorem derivative_det (x : Chart (m+1)) : (derivative x).det = exp (∑ i, x i) := by
  change LinearMap.det (diagonal (exponent x)).toLin' = _
  rw [LinearMap.det_toLin',det_diagonal,exp_sum]
  rfl

private theorem coord_ne (k : ℕ) : ∀ᵐ u : Chart k, ∀ i, u i ≠ 0 := by
  apply ae_all_iff.mpr
  intro i
  let f : Chart k →ₗ[ℝ] ℝ := LinearMap.proj i
  have h : LinearMap.ker f ≠ ⊤ := by
    intro t
    have mem : (fun _ => (1:ℝ)) ∈ LinearMap.ker f := by rw [t]; trivial
    exact one_ne_zero (LinearMap.mem_ker.mp mem)
  simp only [ae_iff,not_not]
  exact measure_mono_null (fun _ hu => LinearMap.mem_ker.mpr hu) (Measure.addHaar_submodule volume _ h)

theorem logs_ae (m : ℕ) (X Y : ℝ) :
    exponent '' logs m X Y =ᵐ[volume] region m X Y := by
  filter_upwards [coord_ne (m+1)] with u hu
  constructor
  · rintro ⟨x,hx,rfl⟩; exact (log_iff X Y x).mp hx
  · intro h
    have e : exponent (fun i => log (u i)) = u :=
      funext fun i => exp_log (lt_of_le_of_ne (h.1 i) (hu i).symm)
    exact ⟨_,(log_iff X Y _).mpr (by rwa [e]),e⟩

theorem region_compact (hm : 0 < m) (X Y : ℝ) : IsCompact (region m X Y) := by
  rw [← gap_image hm]
  apply (chamber_compact m X Y).image
  simp_rw [funext (gap_affine (m := m) X Y)]
  exact continuous_const.add (diff m X Y).toLin'.continuous_of_finiteDimensional

/-- Lebesgue measure in physical gaps becomes the log-affine density `e^(sum x)`.
The missing coordinate faces have zero Lebesgue measure. -/
theorem log_integral (m : ℕ) (X Y : ℝ) : volume.real (region m X Y) =
    ∫ x in logs m X Y, exp (∑ i, x i) := by
  have hi : Function.Injective (exponent (m := m)) :=
    fun _ _ h => funext fun i => exp_injective (congrFun h i)
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume
    (logs_closed m X Y).measurableSet
    (fun x _ => (exponent_hasDeriv x).hasFDerivWithinAt) hi.injOn (fun _ => (1:ℝ))
  rw [setIntegral_const,Measure.real,measure_congr (logs_ae m X Y)] at h
  simpa only [smul_eq_mul,mul_one,derivative_det,abs_of_pos (exp_pos _),Measure.real] using h

theorem log_integrable (hm : 0 < m) (X Y : ℝ) :
    IntegrableOn (fun x => exp (∑ i, x i)) (logs m X Y) := by
  have hi : Function.Injective (exponent (m := m)) :=
    fun _ _ h => funext fun i => exp_injective (congrFun h i)
  have h := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    (logs_closed m X Y).measurableSet
    (fun x _ => (exponent_hasDeriv x).hasFDerivWithinAt) hi.injOn (fun _ => (1:ℝ))
  have hf : volume (exponent '' logs m X Y) < ⊤ := by
    rw [measure_congr (logs_ae m X Y)]
    exact (region_compact hm X Y).measure_lt_top
  simpa only [derivative_det,smul_eq_mul,mul_one,abs_of_pos (exp_pos _)] using
    h.mp (integrableOn_const hf.ne)

def constant (m : ℕ) := referenceJac m * m.factorial

theorem constant_pos (m : ℕ) : 0 < constant m :=
  mul_pos (referenceJac_pos m) (Nat.cast_pos.mpr (Nat.factorial_pos m))

theorem overlap_integral (hm : 0 < m) (X Y : ℝ) :
    overlap m X Y = constant m * ∫ x in logs m X Y, exp (∑ i, x i) := by
  rw [← log_integral,overlap_eq hm,section_volume,region_volume hm,constant,Nat.factorial_succ]
  push_cast
  ring

theorem overlap_pos (hm : 0 < m) (X Y : ℝ) (hy : exp Y < 2) : 0 < overlap m X Y := by
  rw [overlap_profile hm X Y hy]
  exact mul_pos (mul_pos (ballKappa_pos (Nat.succ_pos _)) (regularSolidAngle_pos (Nat.succ_pos _)))
    (ApexProfile.profile_pos m X Y hy)

#check derivative_det
#check log_integral
#check log_integrable
#check overlap_integral
#print axioms derivative_det
#print axioms log_integral
#print axioms log_integrable
#print axioms overlap_integral

end PachSelection.ApexGap
