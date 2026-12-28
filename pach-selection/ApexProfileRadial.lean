module

public import ApexSlopeBary
import all PachUpperSimplex

@[expose] public section
noncomputable section
namespace PachSelection.ApexProfile
open MeasureTheory Real Set Finset ApexSlope ApexSlope.Bary
open scoped ENNReal Classical

variable {m : ℕ}

/-- Shear from the sum and the last `m` entries to all `m+1` coefficients. -/
def shear (t : ℝ) (v : Chart m) : Chart (m+1) := Fin.cons (t - ∑ j, v j) v

theorem shear_sum (t : ℝ) (v : Chart m) : ∑ i, shear t v i = t := by
  simp [shear,Fin.sum_univ_succ]

theorem shear_ray (t : ℝ) (v : Chart m) : shear t (t • v) = t • coeff v := by
  funext i
  cases i using Fin.cases with
  | zero => simp [shear,coeff,← Finset.mul_sum,mul_sub]
  | succ i => simp [shear,coeff]

private theorem shear_bounds {t : ℝ} {v : Chart m} (hv : shear t v ∈ body (m+1) 1) :
    t ∈ Icc (0:ℝ) 1 ∧ v ∈ body m 1 := by
  have h0 := hv.1 0
  simp only [shear,Fin.cons_zero] at h0
  have hn (i : Fin m) : 0 ≤ v i := by simpa [shear] using hv.1 i.succ
  have h1 := hv.2
  rw [shear_sum] at h1
  have h := sum_nonneg (s := Finset.univ) fun i _ => hn i
  exact ⟨⟨by linarith,h1⟩,hn,by linarith⟩

private theorem shear_cont : Continuous (fun z : ℝ × Chart m => shear z.1 z.2) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases <;> simp only [shear,Fin.cons_zero,Fin.cons_succ] <;> fun_prop

private theorem body_compact (m : ℕ) : IsCompact (body m 1) := coeffBody_compact m 1

private theorem inter_integrable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {Z : Type*} [MeasurableSpace Z] {A : Set Z} (hA : MeasurableSet A)
    {f : X × Y → Z} (hf : Measurable f) :
    Integrable (fun p => A.indicator (fun _ => (1:ℝ)) (f p)) (μ.prod ν) := by
  have e : (fun p => A.indicator (fun _ => (1:ℝ)) (f p)) =
      (f ⁻¹' A).indicator (fun _ => (1:ℝ)) := by
    funext p
    simp [indicator]
  rw [e]
  exact (integrable_const _).indicator (hA.preimage hf)

/-- Shearing on the first coordinate has Jacobian one. -/
private theorem shear_volume {A : Set (Chart (m+1))} (ha : IsCompact A) (sub : A ⊆ body (m+1) 1) :
    volume.real A = ∫ t in Icc (0:ℝ) 1, ∫ v : Chart m,
      A.indicator (fun _ => (1:ℝ)) (shear t v) := by
  let f := A.indicator (fun _ => (1:ℝ))
  let g := fun t v => f (shear t v)
  have hg (t v) (h : g t v ≠ 0) := shear_bounds (sub (show shear t v ∈ A from by
    by_contra hn
    exact h (Set.indicator_of_notMem hn _)))
  have eq (t) : (∫ v in body m 1, g t v) = ∫ v, g t v := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    exact fun v hv => Classical.byContradiction fun h => hv (hg _ _ h).2
  have mp := (volume_preserving_piFinSuccAbove (fun _ : Fin (m+1) => ℝ) 0).symm
  have hf : Integrable f := (integrable_indicator_iff ha.measurableSet).mpr
    (integrableOn_const ha.measure_lt_top.ne)
  have hmp := (mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hf
  have : IsFiniteMeasure (volume.restrict (body m 1)) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
    exact (body_compact m).measure_lt_top⟩
  have hint : Integrable (Function.uncurry g)
      ((volume.restrict (Icc (0:ℝ) 1)).prod (volume.restrict (body m 1))) :=
    inter_integrable ha.measurableSet shear_cont.measurable
  change volume.real A = ∫ t in Icc (0:ℝ) 1, ∫ v, g t v
  simp_rw [← eq]
  rw [integral_integral_swap hint,← integral_indicator_one ha.measurableSet,← mp.integral_comp']
  refine (integral_prod_symm _ hmp).trans ?_
  have inner (v) : (∫ t in Icc (0:ℝ) 1, g t v) = ∫ t, g t v := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    exact fun t ht => Classical.byContradiction fun h => ht (hg _ _ h).1
  simp_rw [inner]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  rotate_left
  · intro v hv
    have he (t) : g t v = 0 := Classical.byContradiction fun h => hv (hg _ _ h).2
    simp [he]
  apply integral_congr_ae
  filter_upwards with v
  simp only [Function.comp_apply,MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.insertNthEquiv,Equiv.coe_fn_mk,Fin.insertNth_zero]
  exact (integral_add_right_eq_self (fun x => f (Fin.cons x v)) (-(∑ j, v j))).symm

private theorem scale_slice {A : Set (Chart (m+1))} (sub : A ⊆ body (m+1) 1)
    (t : ℝ) (ht : 0 < t) :
    (∫ v : Chart m, A.indicator (fun _ => (1:ℝ)) (shear t v)) =
      ∫ u in body m 1, t^m * A.indicator (fun _ => (1:ℝ)) (t • coeff u) := by
  let f := A.indicator (fun _ => (1:ℝ))
  let g := fun v => f (shear t v)
  have h : (∫ u : Chart m, g (t • u)) = (t^m)⁻¹ * ∫ v, g v := by
    rw [← (measurableEmbedding_const_smul₀ ht.ne').integral_map,
      Measure.map_addHaar_smul volume ht.ne',integral_smul_measure,ENNReal.toReal_ofReal (abs_nonneg _),
      abs_inv,abs_pow,abs_of_pos ht,smul_eq_mul]
    simp [Chart]
  have eq (u : Chart m) : g (t • u) = f (t • coeff u) := by simp [g,shear_ray]
  simp_rw [eq] at h
  change (∫ v, g v) = ∫ u in body m 1, t^m * f (t • coeff u)
  rw [integral_const_mul,setIntegral_eq_integral_of_forall_compl_eq_zero,h,
    mul_inv_cancel_left₀ (pow_ne_zero _ ht.ne')]
  intro u hu
  apply indicator_of_notMem
  intro e
  have nn (j) : 0 ≤ coeff u j := (mul_nonneg_iff_of_pos_left ht).mp ((sub e).1 j)
  have h0 := nn 0
  simp only [coeff,Fin.cons_zero,sub_nonneg] at h0
  exact hu ⟨fun j => by simpa [coeff] using nn j.succ,h0⟩

/-- Radial Jacobian `t^m` for a coefficient simplex. No regularity or
boundary assumptions on the radial threshold are needed. -/
theorem radial_volume {A : Set (Chart (m+1))} (ha : IsCompact A) (sub : A ⊆ body (m+1) 1)
    (L : Chart m → ℝ) (hL : ∀ u ∈ body m 1, L u ∈ Icc (0:ℝ) 1)
    (ray : ∀ u ∈ body m 1, ∀ t ∈ Ioc (0:ℝ) 1, t • coeff u ∈ A ↔ t ≤ L u) :
    volume.real A = (∫ u, L u ^ (m+1) ∂uniform m) / ((m+1).factorial:ℝ) := by
  let F := fun t u => t^m * A.indicator (fun _ => (1:ℝ)) (t • coeff u)
  let T := Ioc (0:ℝ) 1
  have : IsFiniteMeasure (volume.restrict (body m 1)) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
    exact (body_compact m).measure_lt_top⟩
  have hint : Integrable (Function.uncurry F)
      ((volume.restrict T).prod (volume.restrict (body m 1))) := by
    have hm : Measurable (fun p : ℝ × Chart m => p.1 • coeff p.2) := by
      apply Measurable.of_eval
      intro i
      exact (measurable_fst.mul ((coeff_cont i).measurable.comp measurable_snd))
    have ht : Integrable (fun t : ℝ => t^m) (volume.restrict T) :=
      (show Continuous (fun t : ℝ => t^m) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have e : Function.uncurry F = ((fun p : ℝ × Chart m => p.1 • coeff p.2) ⁻¹' A).indicator
        (fun p => p.1 ^ m) := by
      funext p
      simp [F,Function.uncurry,indicator]
    rw [e]
    exact (ht.comp_fst _).indicator (ha.measurableSet.preimage hm)
  have inner (u : Chart m) (hu : u ∈ body m 1) : (∫ t in T, F t u) = L u^(m+1) / ((m:ℝ)+1) := by
    have eq : (fun t => F t u) =ᵐ[volume.restrict T] (Iic (L u)).indicator (fun t => t^m) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      simp [F,indicator,ray u hu t ht]
    rw [integral_congr_ae eq,setIntegral_indicator measurableSet_Iic,
      show T ∩ Iic (L u) = Ioc 0 (L u) by
        ext t
        exact ⟨fun ⟨a,b⟩ => ⟨a.1,b⟩,fun a => ⟨⟨a.1,a.2.trans (hL u hu).2⟩,a.2⟩⟩,
      ← intervalIntegral.integral_of_le (hL u hu).1,integral_pow]
    simp
  rw [shear_volume ha sub,integral_Icc_eq_integral_Ioc]
  trans ∫ t in T, ∫ u in body m 1, F t u
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using scale_slice sub t ht.1
  rw [integral_integral_swap hint]
  trans ∫ u in body m 1, L u^(m+1) / ((m:ℝ)+1)
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem (body_compact m).measurableSet] with u hu using inner u hu
  have hv : volume.real (body m 1) = 1/(m.factorial:ℝ) := coeff_simplex_volume m
  unfold Measure.real at hv
  rw [integral_div,uniform,integral_smul_measure,ENNReal.toReal_inv,hv,one_div,inv_inv,smul_eq_mul,
    Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  field_simp

#check radial_volume
#print axioms radial_volume

end PachSelection.ApexProfile
