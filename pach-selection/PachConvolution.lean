module

public import PachSection

/-! # The central section of a centered convolution dominates the average -/

@[expose] public section
namespace PachSelection

open Module Metric MeasureTheory Real Filter Topology Set
open scoped Pointwise InnerProductSpace

variable {W D : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [MeasurableSpace D] [BorelSpace D]
    {Q : Set W} {A : Set D}

private theorem odd_integral_zero (μ : Measure D) [μ.IsNegInvariant]
    (hA : IsCompact A) (hsym : ∀ x ∈ A, -x ∈ A) (L : D →L[ℝ] ℝ) :
    ∫ y in A, L y ∂μ = 0 := by
  have he : (fun y => A.indicator L (-y)) = fun y => -A.indicator L y := by
    funext y
    by_cases hy : y ∈ A
    · rw [indicator_of_mem (hsym _ hy), indicator_of_mem hy, map_neg]
    · have hny : -y ∉ A := fun h => hy (by simpa using hsym _ h)
      rw [indicator_of_notMem hny, indicator_of_notMem hy, neg_zero]
  have h := integral_neg_eq_self (A.indicator L) μ
  rw [he, integral_neg, integral_indicator hA.measurableSet] at h
  linarith only [h]

private theorem section_integral (μ : Measure D) [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    [IsFiniteMeasureOnCompacts μ] (B : W →ₗ[ℝ] D) (L : D →L[ℝ] ℝ)
    (hQ : IsCompact Q) (hmean : ∫ z in Q, z = 0)
    (hA : IsCompact A) (hsym : ∀ x ∈ A, -x ∈ A) :
    (∫ z : W, ∫ y : D, (shiftSection Q A B y).indicator (fun _ => 1 + L y) z ∂μ) =
      μ.real A * volume.real Q := by
  let M := L.comp B.toContinuousLinearMap
  have point (z : W) : (∫ y : D, (shiftSection Q A B y).indicator (fun _ => 1 + L y) z ∂μ) =
      Q.indicator (fun z => (1 + M z) * μ.real A) z := by
    rw [← integral_add_left_eq_self _ (B z)]
    by_cases hz : z ∈ Q
    · rw [indicator_of_mem hz]
      have he : (fun y => (shiftSection Q A B (B z + y)).indicator
          (fun _ => 1 + L (B z + y)) z) = A.indicator (fun y => (1 + M z) + L y) := by
        classical
        funext y
        change (if z ∈ shiftSection Q A B (B z + y) then 1 + L (B z + y) else 0) =
          A.indicator (fun y => (1 + M z) + L y) y
        have iff_mem : z ∈ shiftSection Q A B (B z + y) ↔ y ∈ A := by
          change z ∈ Q ∧ B z + y - B z ∈ A ↔ y ∈ A
          rw [and_iff_right hz, add_sub_cancel_left]
        simp only [iff_mem, indicator, map_add, ← add_assoc, show M z = L (B z) from rfl]
      rw [he, integral_indicator hA.measurableSet,
        integral_add (integrableOn_const hA.measure_lt_top.ne)
          (L.continuous.continuousOn.integrableOn_compact hA),
        odd_integral_zero μ hA hsym L, setIntegral_const, smul_eq_mul, add_zero, mul_comm]
    · simp [shiftSection, indicator, hz]
  simp_rw [point]
  have hM : Integrable M (volume.restrict Q) := M.continuous.continuousOn.integrableOn_compact hQ
  have hI : Integrable (fun z : W => z) (volume.restrict Q) :=
    continuous_id.continuousOn.integrableOn_compact hQ
  rw [integral_indicator hQ.measurableSet, integral_mul_const,
    integral_add (integrableOn_const hQ.measure_lt_top.ne) hM, M.integral_comp_comm hI, hmean,
    map_zero, add_zero, setIntegral_const, smul_eq_mul, mul_one, mul_comm]

/-- A sharp average-density bound. It uses no regularity of the marginal
    beyond compactness of the set defining the joint constraints. -/
theorem centered_convolution (μ : Measure D) [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    [IsFiniteMeasureOnCompacts μ] [SFinite μ] (B : W →ₗ[ℝ] D) (hd : 0 < finrank ℝ W)
    (hQ : IsCompact Q) (hcQ : Convex ℝ Q) (h0Q : 0 ∈ interior Q)
    (hmean : ∫ z in Q, z = 0) (hA : IsCompact A) (hcA : Convex ℝ A) (h0A : 0 ∈ interior A)
    (hsym : ∀ x ∈ A, -x ∈ A) :
    μ.real A * volume.real Q ≤ μ.real (A + B '' Q) * volume.real (shiftSection Q A B 0) := by
  obtain ⟨L, hL⟩ := shiftSection_support B hd hQ hcQ h0Q hA hcA h0A
  let T := A + B '' Q
  have hT : IsCompact T := hA.add (hQ.image B.continuous_of_finiteDimensional)
  let S : Set (D × W) := {p | p.2 ∈ shiftSection Q A B p.1}
  have hS : IsCompact S := by
    have hsub : S ⊆ T ×ˢ Q := by
      rintro ⟨y, z⟩ ⟨hz, hy⟩
      exact ⟨⟨_, hy, _, ⟨z, hz, rfl⟩, sub_add_cancel _ _⟩, hz⟩
    exact (hT.prod hQ).of_isClosed_subset ((hQ.isClosed.preimage continuous_snd).inter
      (hA.isClosed.preimage (continuous_fst.sub (B.continuous_of_finiteDimensional.comp
        continuous_snd)))) hsub
  let F : D × W → ℝ := fun p => (shiftSection Q A B p.1).indicator (fun _ => 1 + L p.1) p.2
  have hint : Integrable F (μ.prod volume) := by
    change Integrable (S.indicator (fun p => 1 + L p.1)) _
    exact (integrable_indicator_iff hS.measurableSet).mpr
      ((continuous_const.add (L.continuous.comp continuous_fst)).continuousOn.integrableOn_compact hS)
  have he : (∫ p, F p ∂μ.prod volume) = μ.real A * volume.real Q := by
    rw [integral_prod_symm F hint]
    exact section_integral μ B L hQ hmean hA hsym
  rw [← he, integral_prod F hint, ← smul_eq_mul, ← setIntegral_const,
    ← integral_indicator hT.measurableSet]
  refine integral_mono hint.integral_prod_left ((integrable_indicator_iff hT.measurableSet).mpr
    (integrableOn_const hT.measure_lt_top.ne)) ?_
  intro y
  change (∫ z, (shiftSection Q A B y).indicator (fun _ => 1 + L y) z) ≤ _
  by_cases hy : y ∈ T
  · rw [indicator_of_mem hy, integral_indicator (shiftSection_compact B hQ hA y).measurableSet,
      setIntegral_const, smul_eq_mul, mul_comm]
    exact hL y
  · have he' : shiftSection Q A B y = ∅ := eq_empty_iff_forall_notMem.mpr fun z hz =>
      hy ⟨_, hz.2, _, ⟨z, hz.1, rfl⟩, sub_add_cancel _ _⟩
    rw [indicator_of_notMem hy, he']
    simp

end PachSelection
