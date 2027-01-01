module

public import CodeShift

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace

namespace GaussianOrthoplex

variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin (2 * d)

/-- Break ties by choosing the least maximizing label, including for repeated signals. -/
theorem exists_peak_decoder (u : I → E) :
    ∃ D : E → I, Measurable D ∧ ∀ x, ⟪u (D x), x⟫ = codePeak u x := by
  classical
  let H (x : E) := Finset.univ.filter fun i => ⟪u i, x⟫ = codePeak u x
  have hH (x : E) : (H x).Nonempty := by
    obtain ⟨i, hi⟩ := codePeak_attained u x
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let D (x : E) := (H x).min' (hH x)
  have hD (x : E) : ⟪u (D x), x⟫ = codePeak u x :=
    (Finset.mem_filter.mp (Finset.min'_mem (H x) (hH x))).2
  refine ⟨D, measurable_to_countable' fun i => ?_, hD⟩
  have he : D ⁻¹' {i} = {x | ⟪u i, x⟫ = codePeak u x} ∩
      ⋂ j : I, {x | ⟪u j, x⟫ = codePeak u x → i ≤ j} := by
    ext x
    change D x = i ↔ _
    constructor
    · intro hx
      subst i
      exact ⟨hD x, mem_iInter.mpr fun j h =>
        Finset.min'_le (H x) j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)⟩
    · rintro ⟨hx, hy⟩
      exact le_antisymm (Finset.min'_le (H x) i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx⟩))
        ((mem_iInter.mp hy (D x)) (hD x))
  have hm (j : I) : MeasurableSet {x | ⟪u j, x⟫ = codePeak u x} :=
    (isClosed_eq (continuous_const.inner continuous_id) (codePeak_continuous u)).measurableSet
  rw [he]
  refine (hm i).inter (MeasurableSet.iInter fun j => ?_)
  by_cases hij : i ≤ j
  · simp [hij]
  · simp only [hij, imp_false]
    exact (hm j).compl

/-- Uniform prior, signal `a • u i`, and additive independent standard Gaussian noise. -/
noncomputable def decodeSuccess {d : ℕ} (u : Fin (2 * d) → EuclideanSpace ℝ (Fin d)) (a : ℝ)
    (D : EuclideanSpace ℝ (Fin d) → Fin (2 * d)) : ℝ :=
  (∑ i, (stdGaussian (EuclideanSpace ℝ (Fin d))).real {x | D (x + a • u i) = i}) / (2 * d)

omit [NeZero d] in
theorem decodeSuccess_integral {u : I → E} (hu : ∀ i, ‖u i‖ = 1) (a : ℝ) {D : E → I}
    (hD : Measurable D) :
    decodeSuccess u a D = (Real.exp (-(a ^ 2) / 2) / (2 * d)) *
      ∫ x, Real.exp (a * ⟪u (D x), x⟫) ∂stdGaussian E ∧
    Integrable (fun x => Real.exp (a * ⟪u (D x), x⟫)) (stdGaussian E) := by
  let f (i : I) := (D ⁻¹' {i}).indicator (fun x => Real.exp (a * ⟪u i, x⟫))
  have hf (i : I) : Integrable (f i) (stdGaussian E) :=
    (projection_exp_integrable (hu i) a).indicator (hD (measurableSet_singleton i))
  have he : (fun x => Real.exp (a * ⟪u (D x), x⟫)) = (fun x => ∑ i, f i x) := by
    funext x
    rw [Finset.sum_eq_single (D x)]
    · exact (Set.indicator_of_mem (show x ∈ D ⁻¹' {D x} from rfl)
        (fun y => Real.exp (a * ⟪u (D x), y⟫))).symm
    · intro j _ h
      exact Set.indicator_of_notMem (show x ∉ D ⁻¹' {j} from h.symm)
        (fun y => Real.exp (a * ⟪u j, y⟫))
    · simp
  have hshift (i : I) : (stdGaussian E).real {x | D (x + a • u i) = i} =
      Real.exp (-(a ^ 2) / 2) * ∫ x, f i x ∂stdGaussian E :=
    code_cell_shift (hu i) a (hD (measurableSet_singleton i))
  constructor
  · unfold decodeSuccess
    simp_rw [hshift]
    rw [← Finset.mul_sum, he, integral_finsetSum _ (fun i _ => hf i)]
    ring
  · rw [he]
    exact integrable_finsetSum _ fun i _ => hf i

theorem maximum_decoding_identity {u : I → E} (hu : ∀ i, ‖u i‖ = 1) {a : ℝ} (ha : 0 < a) :
    IsGreatest {p : ℝ | ∃ D : E → I, Measurable D ∧ decodeSuccess u a D = p}
      ((Real.exp (-(a ^ 2) / 2) / (2 * d)) * codeMoment u a) := by
  constructor
  · obtain ⟨D, hD, he⟩ := exists_peak_decoder u
    refine ⟨D, hD, ?_⟩
    rw [(decodeSuccess_integral hu a hD).1, codeMoment]
    simp_rw [he]
  · rintro p ⟨D, hD, rfl⟩
    obtain ⟨he, hi⟩ := decodeSuccess_integral hu a hD
    rw [he, codeMoment]
    exact mul_le_mul_of_nonneg_left (integral_mono hi (codeExp_integrable hu a)
      (fun x => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_codePeak u x (D x)) ha.le)))
      (by positivity)

end GaussianOrthoplex
