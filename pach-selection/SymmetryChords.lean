module

public import SymmetryEnergy
public import SymmetrySections

@[expose] public section
noncomputable section
namespace PachSelection.OrthantWitness.Symmetry
open MeasureTheory Set Filter
open scoped Convolution
variable {d : ℕ} {C : Set (V d)}
local notation "L" => ContinuousLinearMap.mul ℝ ℝ

def mark (C : Set (V d)) : V d → ℝ := C.indicator 1

def chord (C : Set (V d)) := mark C ⋆[L] mark C

def difference (C : Set (V d)) := mark C ⋆[L] (fun z => mark C (-z))

lemma mark_integrable (hc : IsCompact C) : Integrable (mark C) :=
  (integrable_indicator_iff hc.measurableSet).mpr (integrableOn_const hc.measure_lt_top.ne)

lemma reflected (hc : IsCompact C) : Integrable (fun z => mark C (-z)) := by
  simpa only [zero_sub] using (mark_integrable hc).comp_sub_left 0

lemma mark_total (hc : IsCompact C) : (∫ x, mark C x) = volume.real C :=
  integral_indicator_one hc.measurableSet

lemma chord_at (hc : IsCompact C) (x : V d) :
    chord C x = volume.real (core C ((2:ℝ)⁻¹ • x)) := by
  rw [core_convolution hc,smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
  rfl

lemma difference_at (hc : IsCompact C) (x : V d) : difference C x = volume.real (slice C x) := by
  classical
  rw [difference,convolution_mul,← integral_indicator_one (compact_slice hc x).measurableSet]
  apply integral_congr_ae
  filter_upwards with z
  rw [neg_sub]
  by_cases h₁ : z ∈ C <;> by_cases h₂ : z-x ∈ C <;> simp [mark,slice,indicator,h₁,h₂]

lemma chord_bounds (hc : IsCompact C) (x : V d) : 0 ≤ chord C x ∧ chord C x ≤ volume.real C := by
  constructor
  · rw [chord_at hc]
    exact measureReal_nonneg
  · rw [chord,convolution_mul,← mark_total hc]
    have hi := mark_integrable hc
    refine integral_mono ?_ hi ?_
    · exact hi.mul_bdd (hi.comp_sub_left x).aestronglyMeasurable (c:=1)
        (Eventually.of_forall fun z => by by_cases h : x-z ∈ C <;> simp [mark,indicator,h])
    · intro z
      by_cases h₁ : z ∈ C <;> by_cases h₂ : x-z ∈ C <;> simp [mark,indicator,h₁,h₂]

lemma chord_total (hc : IsCompact C) : (∫ x, chord C x) = (volume.real C)^2 := by
  rw [chord,integral_convolution _ (mark_integrable hc) (mark_integrable hc),mark_total hc,sq]
  rfl

lemma difference_total (hc : IsCompact C) : (∫ x, difference C x) = (volume.real C)^2 := by
  have h : (∫ x, mark C (-x)) = volume.real C := by
    simpa only [zero_sub] using (integral_sub_left_eq_self (mark C) volume 0).trans (mark_total hc)
  rw [difference,integral_convolution _ (mark_integrable hc) (reflected hc),mark_total hc,h,sq]
  rfl

theorem energy_eq (hc : IsCompact C) : (∫ x, chord C x ^ 2) = ∫ x, difference C x ^ 2 := by
  apply energy (mark_integrable hc) (mark_integrable hc) (A:=volume.real C) (B:=1)
  · intro x
    by_cases h : x ∈ C <;> simp [mark,indicator,h]
  · intro x
    change ‖chord C x‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (chord_bounds hc x).1]
    exact (chord_bounds hc x).2
  · intro x
    change ‖difference C x‖ ≤ _
    rw [difference_at hc,Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
    exact measureReal_mono (fun _ h => h.1) hc.measure_lt_top.ne

end PachSelection.OrthantWitness.Symmetry
