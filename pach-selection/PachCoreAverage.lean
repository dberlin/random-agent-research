module

public import PachSeparatedVolume

@[expose] public section
noncomputable section
namespace PachSelection.OrthantWitness
open MeasureTheory Set
open scoped Convolution
variable {d : ℕ} {C : Set (V d)}

/-- Convolution at twice the center counts exactly the two endpoints
of a centered chord. Translation preserves the volume of the fiber. -/
lemma core_convolution (hc : IsCompact C) (u : V d) :
    let χ := C.indicator (1 : V d → ℝ)
    volume.real (core C u) = (χ ⋆[ContinuousLinearMap.mul ℝ ℝ] χ) ((2:ℝ) • u) := by
  classical
  intro χ
  rw [convolution_mul,← integral_add_left_eq_self _ u,
    ← integral_indicator_one (core_compact hc u).measurableSet]
  apply integral_congr_ae
  filter_upwards with z
  rw [show (2:ℝ) • u - (u+z) = u-z by rw [two_smul]; abel]
  by_cases h₁ : u+z ∈ C <;> by_cases h₂ : u-z ∈ C <;> simp [χ,core,indicator,h₁,h₂]

lemma core_outside (hv : Convex ℝ C) (u : V d) (hu : u ∉ C) : volume.real (core C u) = 0 :=
  le_antisymm (not_lt.mp (fun h => hu (core_center hv h))) measureReal_nonneg

/-- The exact averaging identity of Proposition 4. -/
theorem core_integral (hc : IsCompact C) (hv : Convex ℝ C) :
    (∫ u in C, volume.real (core C u)) = ((2:ℝ)^d)⁻¹*(volume.real C)^2 := by
  let χ := C.indicator (1 : V d → ℝ)
  let g := χ ⋆[ContinuousLinearMap.mul ℝ ℝ] χ
  have hi : Integrable χ := (integrable_indicator_iff hc.measurableSet).mpr
    (integrableOn_const hc.measure_lt_top.ne)
  have hg : (∫ y, g y) = (volume.real C)^2 := by
    have hχ : (∫ x, χ x) = volume.real C := integral_indicator_one hc.measurableSet
    unfold g
    rw [integral_convolution _ hi hi,hχ,sq]
    rfl
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (core_outside hv)]
  calc
    _ = ∫ u : V d, g ((2:ℝ) • u) := integral_congr_ae (Filter.Eventually.of_forall (core_convolution hc))
    _ = _ := by
      rw [Measure.integral_comp_smul_of_nonneg volume g 2 (hR := by norm_num),hg,smul_eq_mul]
      simp [V]

/-- Unconditional one-body lower bound; no symmetry theorem is needed. -/
theorem elementary_core (d : ℕ) : CoreBound d ((2:ℝ)^d)⁻¹ := by
  intro C hc hv hi
  have hp : 0 < volume C :=
    (isOpen_interior.measure_pos volume hi).trans_le (measure_mono interior_subset)
  have hr : 0 < volume.real C := ENNReal.toReal_pos hp.ne' hc.measure_lt_top.ne
  have hint : IntegrableOn (fun u => volume.real (core C u)) C := by
    by_contra h
    have hzero := integral_undef h
    have he := core_integral hc hv
    have hpos : 0 < (∫ u in C, volume.real (core C u)) := by rw [he]; positivity
    exact hpos.ne' hzero
  obtain ⟨u,_,hu⟩ := exists_setAverage_le hp.ne' hc.measure_lt_top.ne hint
  refine ⟨u,le_trans (le_of_eq ?_) hu⟩
  rw [setAverage_eq,smul_eq_mul,core_integral hc hv]
  field_simp

end PachSelection.OrthantWitness
