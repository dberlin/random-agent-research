module

public import Mathlib

@[expose] public section
noncomputable section
namespace PachSelection.FloorCube
open MeasureTheory Metric Real Finset
open scoped Classical ENNReal

variable {ι : Type*} [Fintype ι] {R : ℝ}

def segment (R : ℝ) := Set.Ioo (-R) R

def intervalLaw (R : ℝ) : Measure ℝ := (volume (segment R))⁻¹ • volume.restrict (segment R)

def law (ι : Type*) [Fintype ι] (R : ℝ) : Measure (ι → ℝ) := Measure.pi fun _ => intervalLaw R

theorem length (R : ℝ) : volume (segment R) = ENNReal.ofReal (2*R) := by
  rw [segment,Real.volume_Ioo,sub_neg_eq_add,two_mul]

theorem interval_probability (hR : 0 < R) : IsProbabilityMeasure (intervalLaw R) where
  measure_univ := by
    rw [intervalLaw,smul_apply,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,
      smul_eq_mul,length R,ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top]

theorem probability (ι : Type*) [Fintype ι] (hR : 0 < R) : IsProbabilityMeasure (law ι R) := by
  let : IsProbabilityMeasure (intervalLaw R) := interval_probability hR
  unfold law
  infer_instance

theorem ball_eq (ι : Type*) [Fintype ι] (hR : 0 < R) :
    ball (0 : ι → ℝ) R = Set.univ.pi (fun _ => segment R) := by
  ext x
  rw [mem_ball,dist_pi_lt_iff hR]
  simp [segment,Set.mem_pi,abs_lt]

private theorem prod_volume (s : ι → Set ℝ) : volume (Set.univ.pi s) = ∏ i, volume (s i) :=
  Measure.pi_pi (fun _ => volume) s

theorem volume_eq (ι : Type*) [Fintype ι] (hR : 0 < R) :
    volume.real (ball (0 : ι → ℝ) R) = (2*R)^Fintype.card ι := by
  rw [Measure.real,ball_eq ι hR,prod_volume]
  simp only [length R,prod_const,card_univ,ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*R)]

theorem law_eq (ι : Type*) [Fintype ι] (hR : 0 < R) :
    law ι R = (volume (ball (0 : ι → ℝ) R))⁻¹ • volume.restrict (ball (0 : ι → ℝ) R) := by
  let : IsProbabilityMeasure (intervalLaw R) := interval_probability hR
  refine Measure.pi_eq fun s hs => ?_
  have e : Set.univ.pi s ∩ ball (0 : ι → ℝ) R = Set.univ.pi (fun i => s i ∩ segment R) := by
    rw [ball_eq ι hR]
    ext x
    simp [Set.mem_pi,forall_and]
  rw [smul_apply,Measure.restrict_apply (MeasurableSet.univ_pi hs),e,
    ball_eq ι hR,prod_volume,prod_volume,smul_eq_mul]
  simp only [intervalLaw,smul_apply,Measure.restrict_apply (hs _),smul_eq_mul,
    Finset.prod_mul_distrib,prod_const,card_univ,ENNReal.inv_pow]

theorem law_integral (hR : 0 < R) (f : (ι → ℝ) → ℝ) :
    (∫ x, f x ∂law ι R) = ((2*R)^Fintype.card ι)⁻¹ * ∫ x in ball (0 : ι → ℝ) R, f x := by
  rw [law_eq ι hR,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,← Measure.real,volume_eq ι hR]

theorem continuous_integrable (hR : 0 < R) {f : (ι → ℝ) → ℝ} (hf : Continuous f) :
    Integrable f (law ι R) := by
  rw [law_eq ι hR]
  have hn : volume (ball (0 : ι → ℝ) R) ≠ 0 := (measure_ball_pos _ _ hR).ne'
  have hi : IntegrableOn f (closedBall 0 R) := hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  exact (hi.mono_set ball_subset_closedBall).smul_measure (ENNReal.inv_ne_top.mpr hn)

private theorem interval_integral (hR : 0 < R) (n : ℕ) :
    (∫ t, t^n ∂intervalLaw R) = (2*R)⁻¹ * ((R^(n+1)-(-R)^(n+1))/((n:ℝ)+1)) := by
  rw [intervalLaw,integral_smul_measure,ENNReal.toReal_inv,length R,
    ENNReal.toReal_ofReal (by positivity),smul_eq_mul,segment,setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -R ≤ R),integral_pow]

private theorem mean_zero (hR : 0 < R) : (∫ x, x ∂intervalLaw R) = 0 := by
  simpa using interval_integral hR 1

private theorem moment (hR : 0 < R) (i : ι) (f : ℝ → ℝ) :
    (∫ x, f (x i) ∂law ι R) = ∫ x, f x ∂intervalLaw R := by
  let : IsProbabilityMeasure (intervalLaw R) := interval_probability hR
  let g := fun j : ι => if j=i then f else fun _ => (1:ℝ)
  have e (x : ι → ℝ) : f (x i) = ∏ j, g j (x j) := by
    simp [g,ite_apply]
  simp_rw [e]
  rw [law,integral_fintype_prod_eq_prod]
  have t (j : ι) : (∫ x, g j x ∂intervalLaw R) = if j=i then ∫ x, f x ∂intervalLaw R else 1 := by
    unfold g; split <;> simp
  simp [t]

theorem mean (hR : 0 < R) (i : ι) : (∫ x, x i ∂law ι R) = 0 :=
  (moment hR i id).trans (mean_zero hR)

theorem second (hR : 0 < R) (i : ι) : (∫ x, x i ^ 2 ∂law ι R) = R^2/3 := by
  rw [moment hR i (fun x => x^2),interval_integral hR]
  norm_num
  field_simp
  ring

theorem cross (hR : 0 < R) {i j : ι} (h : i ≠ j) : (∫ x, x i * x j ∂law ι R) = 0 := by
  let : IsProbabilityMeasure (intervalLaw R) := interval_probability hR
  let f := fun l : ι => fun t : ℝ => (if l=i then t else 1)*(if l=j then t else 1)
  have e (x : ι → ℝ) : x i * x j = ∏ l, f l (x l) := by
    unfold f
    rw [Finset.prod_mul_distrib]
    simp
  simp_rw [e]
  rw [law,integral_fintype_prod_eq_prod]
  apply Finset.prod_eq_zero (mem_univ i)
  simpa [f,h] using mean_zero hR

#check law_eq
#check mean
#check second
#check cross
#print axioms law_eq
#print axioms mean
#print axioms second
#print axioms cross

end PachSelection.FloorCube
