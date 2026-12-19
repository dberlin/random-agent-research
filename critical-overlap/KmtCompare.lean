module
public import GridLaw

@[expose] public section
namespace CriticalOverlap
noncomputable section
open MeasureTheory ProbabilityTheory Real Finset PaperLib.Probability.Concentration
open scoped ENNReal

/-- The indicator of `s` is bounded by that of `t` plus the rescaled moment
whenever `s` implies `t` below the cutoff. -/
private lemma compare_of_moment {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {s t : Set X}
    (hs : MeasurableSet s) (ht : MeasurableSet t)
    {M : X → ℝ} {C d : ℝ} (hd : 0 < d) (hC : 0 ≤ C)
    (hm : (∫⁻ x, ENNReal.ofReal (M x) ∂μ) ≤ ENNReal.ofReal C)
    (hsub : ∀ x ∈ s, M x < d → x ∈ t) :
    μ.real s ≤ μ.real t + C / d := by
  have he := div_nonneg hC hd.le
  apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg measureReal_nonneg he)).mp
  rw [ENNReal.ofReal_add measureReal_nonneg he, ofReal_measureReal, ofReal_measureReal,
    div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hd.le),
    ← lintegral_indicator_one hs, ← lintegral_indicator_one ht]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul' le_rfl hm))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left (measurable_one.indicator ht)]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem hx]
    by_cases hxt : x ∈ t
    · rw [Set.indicator_of_mem hxt]
      exact le_self_add
    · refine le_trans ?_ le_add_self
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hd.le), ← div_eq_inv_mul]
      exact ENNReal.one_le_ofReal.mpr ((one_le_div hd).mpr (le_of_not_gt fun h =>
        hxt (hsub x hx h)))
  · rw [Set.indicator_of_notMem hx]
    exact zero_le

private def gridDeviation (n : ℕ) (z : (Fin n → ℝ) × (Fin n → ℝ)) :=
  (range (n + 1)).sup' ⟨0, by simp⟩ fun j => |prefixSum n j z.1 - prefixSum n j z.2|

private lemma measurable_gridDeviation (n : ℕ) : Measurable (gridDeviation n) :=
  measurable_finset_sup' (range (n + 1)) ⟨0, by simp⟩
    (f := fun j (z : (Fin n → ℝ) × (Fin n → ℝ)) => |prefixSum n j z.1 - prefixSum n j z.2|)
    fun j _ => continuous_abs.measurable.comp
      (((measurable_prefixSum n j).comp measurable_fst).sub
        ((measurable_prefixSum n j).comp measurable_snd))

/-- A single coupling compares all events whose inclusion holds when the
two paths are within `r` at every grid point. -/
theorem grid_coupling_compare (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hbound : ∃ B : ℝ, 1 ≤ B ∧ ∀ᵐ x ∂ν, |x| ≤ B)
    (hmean : (∫ x, x ∂ν) = 0) (hvar : (∫ x, x ^ 2 ∂ν) = 1) :
    ∃ (lam K : ℝ) (A : ℕ), 0 < lam ∧ 1 ≤ K ∧
      ∀ n : ℕ, 1 ≤ n → ∃ μ : Measure ((Fin n → ℝ) × (Fin n → ℝ)),
        IsProbabilityMeasure μ ∧
        MeasurePreserving Prod.fst μ (Measure.pi fun _ : Fin n => ν) ∧
        MeasurePreserving Prod.snd μ (stdGaussPi n) ∧
        ∀ (r : ℝ) {s t : Set ((Fin n → ℝ) × (Fin n → ℝ))},
          MeasurableSet s → MeasurableSet t →
          (∀ z ∈ s, (∀ j : Fin (n+1), |prefixSum n j.val z.1 - prefixSum n j.val z.2| ≤ r) →
            z ∈ t) →
          μ.real s ≤ μ.real t + K * (n : ℝ) ^ A / Real.exp (lam * r) := by
  obtain ⟨B, hB, hsupp⟩ := hbound
  obtain ⟨lam, _, K, A, hlam, _, hK, _, hmax⟩ :=
    boundedTreeKernel_exp_moments hB hsupp hmean hvar
  refine ⟨lam, K, A, hlam, hK, fun n hn => ?_⟩
  let μ := Measure.pi fun _ : Fin n => ν
  let κ : Kernel (Fin n → ℝ) (Fin n → ℝ) :=
    ⟨boundedTreeKernel ν n, measurable_boundedTreeKernel ν n⟩
  let : IsMarkovKernel κ := ⟨fun x => isProbabilityMeasure_boundedTreeKernel ν n x⟩
  refine ⟨μ ⊗ₘ κ, inferInstance, ⟨measurable_fst, Measure.fst_compProd μ κ⟩,
    ⟨measurable_snd, (Measure.snd_compProd μ κ).trans
      (boundedTreeKernel_marginal_eq_stdGaussPi (ν := ν) hn)⟩, ?_⟩
  have hm : (∫⁻ z, ENNReal.ofReal (Real.exp (lam * gridDeviation n z)) ∂(μ ⊗ₘ κ)) ≤
      ENNReal.ofReal (K * (n : ℝ) ^ A) := by
    have hmeas : Measurable fun z => ENNReal.ofReal (Real.exp (lam * gridDeviation n z)) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul (measurable_gridDeviation n)))
    rw [Measure.lintegral_compProd hmeas]
    exact hmax hn
  have hC : 0 ≤ K * (n : ℝ) ^ A := mul_nonneg (zero_le_one.trans hK) (by positivity)
  intro r s t hs ht hsub
  refine compare_of_moment hs ht (Real.exp_pos _) hC hm fun z hz hlt => hsub z hz fun j => ?_
  have hlt' := (mul_lt_mul_iff_right₀ hlam).mp (Real.exp_lt_exp.mp hlt)
  exact le_trans (Finset.le_sup' (fun i => |prefixSum n i z.1 - prefixSum n i z.2|)
    (mem_range.mpr j.isLt)) hlt'.le

/-- Compare survival on the entire grid under the scalar law and the Gaussian
law, shifting the barrier by the allowed prefix discrepancy `r`. -/
theorem grid_compare (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hbound : ∃ B : ℝ, 1 ≤ B ∧ ∀ᵐ x ∂ν, |x| ≤ B)
    (hmean : (∫ x, x ∂ν) = 0) (hvar : (∫ x, x ^ 2 ∂ν) = 1) :
    ∃ (lam K : ℝ) (A : ℕ), 0 < lam ∧ 1 ≤ K ∧
      ∀ n : ℕ, 1 ≤ n → ∀ h r : ℝ, 0 ≤ r →
        let e := K * (n : ℝ) ^ A / Real.exp (lam * r)
        (stdGaussPi n).real (grid n (h - r)) - e ≤ gridLaw ν n h ∧
        gridLaw ν n h ≤ (stdGaussPi n).real (grid n (h + r)) + e := by
  obtain ⟨lam, K, A, hlam, hK, hc⟩ := grid_coupling_compare ν hbound hmean hvar
  refine ⟨lam, K, A, hlam, hK, fun n hn h r _ => ?_⟩
  obtain ⟨μ, _, hfst, hsnd, hcmp⟩ := hc n hn
  dsimp only [gridLaw]
  rw [← hfst.measureReal_preimage (measurableSet_grid n h).nullMeasurableSet,
    ← hsnd.measureReal_preimage (measurableSet_grid n (h - r)).nullMeasurableSet,
    ← hsnd.measureReal_preimage (measurableSet_grid n (h + r)).nullMeasurableSet,
    sub_le_iff_le_add]
  constructor
  · refine hcmp r (measurable_snd (measurableSet_grid n (h - r)))
      (measurable_fst (measurableSet_grid n h)) fun z hz hclose j => ?_
    linarith [(abs_le.mp (hclose j)).2, hz j]
  · refine hcmp r (measurable_fst (measurableSet_grid n h))
      (measurable_snd (measurableSet_grid n (h + r))) fun z hz hclose j => ?_
    linarith [(abs_le.mp (hclose j)).1, hz j]

end
end CriticalOverlap
