module

public import ApexSlope

@[expose] public section
noncomputable section
namespace PachSelection.ApexSlope
open MeasureTheory Real Set

variable {k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]

private theorem cap_integral (k : ℕ) :
    (∫ t in Ioc (0:ℝ) 1, (1-t)^k) = 1 / ((k:ℝ)+1) := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  have he := intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^k) (1:ℝ)
    (a := (0:ℝ)) (b := (1:ℝ))
  rw [he]
  simp [integral_pow]

private theorem moment_integral (hk : 2 ≤ k) :
    (∫ t in Ioc (0:ℝ) 1, (1-t)^(k-1)*t) = 1 / ((k:ℝ)*(k+1)) := by
  have he (t : ℝ) : (1-t)^(k-1)*t = (1-t)^(k-1)-(1-t)^k := by
    rw [show (1-t)^k = (1-t)^(k-1)*(1-t) by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
    ring
  simp only [he]
  rw [integral_sub,cap_integral,cap_integral,Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one,
    sub_add_cancel]
  · have : 0 < k := by omega
    field_simp
    ring
  · exact (show Continuous (fun t : ℝ => (1-t)^(k-1)) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · exact (show Continuous (fun t : ℝ => (1-t)^k) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self

/-- The second moment is forced by the cap law, without assuming a joint
density for all barycentric coordinates. -/
theorem cap_second (hk : 2 ≤ k) (v : Ω → Radius) (hv : Measurable v)
    (cap : ∀ t ∈ Ioc (0:ℝ) 1, ν.real {x | t ≤ (v x).val} = (1-t)^(k-1)) :
    (∫ x, (v x).val^2 ∂ν) = 2 / ((k:ℝ)*(k+1)) := by
  let I := Ioc (0:ℝ) 1
  let f (x : Ω) (t : ℝ) := if 0 < t ∧ t ≤ (v x).val then t else 0
  have mv : Measurable (fun x => (v x).val) := measurable_subtype_coe.comp hv
  have hi : Integrable (Function.uncurry f) (ν.prod (volume.restrict I)) := by
    have meas : Measurable (Function.uncurry f) :=
      measurable_snd.ite ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (mv.comp measurable_fst))) measurable_const
    apply (integrable_const (1:ℝ)).mono' meas.aestronglyMeasurable
    apply ae_of_all
    intro p
    change ‖f p.1 p.2‖ ≤ 1
    unfold f
    split
    · next hp =>
      rw [Real.norm_eq_abs,abs_of_nonneg hp.1.le]
      exact hp.2.trans (v p.1).property.2
    · simp
  have left (x) : (∫ t in I, f x t) = (v x).val^2 / 2 := by
    have e : f x = (Ioc 0 (v x).val).indicator id := by funext t; simp [f,indicator]
    rw [e,setIntegral_indicator measurableSet_Ioc]
    have h : I ∩ Ioc 0 (v x).val = Ioc 0 (v x).val :=
      inter_eq_self_of_subset_right (fun _ a => ⟨a.1,a.2.trans (v x).property.2⟩)
    rw [h,← intervalIntegral.integral_of_le (v x).property.1]
    simp [integral_id]
  have right : (fun t => ∫ x, f x t ∂ν) =ᵐ[volume.restrict I] fun t => (1-t)^(k-1)*t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have e : (fun x => f x t) = {x | t ≤ (v x).val}.indicator (fun _ => t) := by
      funext x; simp [f,indicator,ht.1]
    rw [e,integral_indicator (measurableSet_le measurable_const mv),setIntegral_const,smul_eq_mul,cap t ht]
  have h := integral_integral_swap (f := f) hi
  simp only [left,integral_div] at h
  rw [integral_congr_ae right,moment_integral hk] at h
  linear_combination 2*h

/-- Coordinate input: a probability space carrying the regular barycentric
coordinates and their one-coordinate cap laws. `radius` is the squared
norm of the associated centered regular-simplex point. -/
theorem coordinate_mean (hk : 2 ≤ k) (v : Fin k → Ω → Radius) (hv : ∀ i, Measurable (v i))
    (cap : ∀ i t, t ∈ Ioc (0:ℝ) 1 → ν.real {x | t ≤ (v i x).val} = (1-t)^(k-1))
    (radius : Ω → Radius) (hr : Measurable radius)
    (eq : ∀ᵐ x ∂ν, (radius x).val = ((k:ℝ) * ∑ i, (v i x).val^2 - 1) / (k+1)) :
    (∫ b, b.val ∂(ν.map radius)) = mean k := by
  have hi (i) : Integrable (fun x => (v i x).val^2) ν := by
    apply (integrable_const (1:ℝ)).mono' (((measurable_subtype_coe.comp (hv i)).pow_const 2).aestronglyMeasurable)
    apply ae_of_all
    intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (v i x).property.1 (v i x).property.2
  rw [integral_map hr.aemeasurable measurable_subtype_coe.aestronglyMeasurable,integral_congr_ae eq,
    integral_div,integral_sub ((integrable_finsetSum _ fun i _ => hi i).const_mul _) (integrable_const _),
    integral_const_mul,integral_finsetSum _ (fun i _ => hi i),integral_const,probReal_univ,one_smul]
  simp only [cap_second hk _ (hv _) (cap _),Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold mean
  have : 0 < k := by omega
  field_simp
  ring

#check cap_second
#check coordinate_mean
#print axioms cap_second
#print axioms coordinate_mean

end PachSelection.ApexSlope
