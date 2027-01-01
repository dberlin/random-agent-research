module

public import UniformIntervalIntegrals
public import SecantNormalization

@[expose] public section
open Set MeasureTheory Real
namespace GaussianOrthoplex.Uniform
open Secant
noncomputable section

variable {s x : ℝ} {H : ℝ → ℝ}

def test (H : ℝ → ℝ) (s : ℝ) : ℝ → ℝ :=
  (Icc (-1 - s) 1).indicator (weight (tiltSec 1 H s))

private theorem recover_test (H : ℝ → ℝ) (s x : ℝ) :
    testDensity 1 H s x = tiltWeight 0 x * test H s x := by
  by_cases hx : x ∈ Icc (-1 - s) 1 <;> simp [testDensity, test, hx, intervalWeight, weight]

theorem sign (h : Hyp 1 H) (hs : s ∈ Icc (-1 / 2) (1 / 2)) (hx : x ≤ 1) :
    0 ≤ (x * (x + 1) - s * (s + 1)) * (H x - test H s x) := by
  have he := h.sign hs hx
  rw [recover_test, ← mul_sub, mul_left_comm] at he
  exact nonneg_of_mul_nonneg_right he (tiltWeight_pos 0 x)

theorem test_integrable (H : ℝ → ℝ) (s : ℝ) : Integrable (test H s) :=
  (integrable_indicator_iff measurableSet_Icc).mpr (continuous_weight _).integrableOn_Icc

theorem test_moment_mul (H : ℝ → ℝ) (s : ℝ) :
    (fun x => x * (x + 1) * test H s x) =
      (Icc (-1 - s) 1).indicator (fun x => x * (x + 1) * weight (tiltSec 1 H s) x) := by
  funext x
  exact (indicator_mul_right _ (fun x => x * (x + 1)) _).symm

theorem test_moment_integrable (H : ℝ → ℝ) (s : ℝ) :
    Integrable (fun x => x * (x + 1) * test H s x) := by
  rw [test_moment_mul]
  apply (integrable_indicator_iff measurableSet_Icc).mpr
  exact ((show Continuous (fun x : ℝ => x * (x + 1)) by fun_prop).fun_mul
    (continuous_weight _)).integrableOn_Icc

theorem test_mass (H : ℝ → ℝ) (hs : -1 - s ≤ 1) :
    raw 1 (test H s) = mass (-1 - s) (tiltSec 1 H s) := test_integral hs _

theorem test_cost (H : ℝ → ℝ) (hs : -1 - s ≤ 1) :
    moment 1 (test H s) = cost (-1 - s) (tiltSec 1 H s) := by
  change raw 1 (fun x => x * (x + 1) * test H s x) = _
  rw [test_moment_mul]
  exact test_integral hs _

theorem mass_match (h : Hyp 1 H) (hi : Integrable H) :
    ∃ s ∈ Icc (-1 / 2) (1 / 2), raw 1 (test H s) = raw 1 H ∨
      s = 1 / 2 ∧ raw 1 (test H s) < raw 1 H := by
  have hstart : raw 1 (test H (-1 / 2)) ≤ raw 1 H := by
    refine integral_mono_ae (test_integrable _ _).restrict hi.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    have he := h.initial (show x ≤ 1 from hx)
    rw [recover_test] at he
    exact (mul_le_mul_iff_right₀ (tiltWeight_pos 0 x)).mp he
  rcases lt_or_ge (raw 1 (test H (1 / 2))) (raw 1 H) with hend | hend
  · exact ⟨_, ⟨by norm_num, le_rfl⟩, Or.inr ⟨rfl, hend⟩⟩
  have hc : ContinuousOn (fun s => mass (-1 - s) (tiltSec 1 H s)) (Icc (-1 / 2) (1 / 2)) :=
    continuous_mass.comp_continuousOn ((continuousOn_const.sub continuousOn_id).prodMk
      h.continuous_tiltSec)
  rw [test_mass H (by norm_num : -1 - -1 / 2 ≤ (1 : ℝ))] at hstart
  rw [test_mass H (by norm_num : -1 - 1 / 2 ≤ (1 : ℝ))] at hend
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) / 2 ≤ 1 / 2) hc ⟨hstart, hend⟩
  exact ⟨s, hs, Or.inl ((test_mass H (s := s) (by linarith [hs.1])).trans he)⟩

end
end GaussianOrthoplex.Uniform
