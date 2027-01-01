module

public import VolumeFrame
public import VolumeContacts
public import VolumeSectionMarginal
public import VolumeMomentUpper
public import UniformSectionScalar

@[expose] public section
open MeasureTheory Set
open scoped RealInnerProductSpace ENNReal

namespace GaussianOrthoplex

variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin (2 * d)

/-- At the endpoint of the comparison the uniform second moment cannot exceed the cube's.
The flat section bounds then all saturate, forcing every opposite supporting plane. -/
theorem unit_tangent_volume_rigidity {u : I → E} (hu : ∀ i, ‖u i‖ = 1)
    (heq : volume (polyhedron u (fun _ => 1)) = ENNReal.ofReal ((2:ℝ)^d)) : IsSignedONB u := by
  let K := polyhedron u (fun _ => 1)
  have hb : Metric.closedBall 0 1 ⊆ K := by
    intro x hx i
    have h := (le_abs_self _).trans (abs_real_inner_le_norm (u i) x)
    rw [hu, one_mul] at h
    exact h.trans (mem_closedBall_zero_iff.mp hx)
  have hf : volume K ≠ ∞ := by rw [show volume K = _ from heq]; exact ENNReal.ofReal_ne_top
  have hbd := inball_finite_volume_bounded one_pos hb hf
  have hclosed : IsClosed K := by
    unfold K polyhedron
    rw [ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_le (continuous_const.inner continuous_id) continuous_const
  obtain ⟨R, hR⟩ := exists_tangent_control hbd
  have hc : IsCompact K := (isCompact_closedBall (0 : E) R).of_isClosed_subset hclosed hR.2.1
  have hinj := tangent_volume_eq_injective hu one_pos (by rw [mul_one]; exact heq)
  let M := volume.real K
  let θ (i : I) := volumeSection u R i 1 / M
  have hp : 0 < M := by
    unfold M K
    rw [measureReal_def, heq, ENNReal.toReal_ofReal (pow_nonneg zero_le_two d)]
    exact pow_pos zero_lt_two d
  have hg (i : I) : 0 < volumeSection u R i 1 :=
    volumeSection_pos hu hinj hR.1 i 1 ⟨by norm_num, le_rfl⟩
  have hθ (i : I) : 0 < θ i := div_pos (hg i) hp
  have hframe : (∑ i, θ i) = d ∧ (∀ x : E, (∑ i, θ i * ⟪u i, x⟫) = 0) ∧
      ∀ x : E, (∑ i, θ i * ⟪x, u i⟫ ^ 2) = ‖x‖ ^ 2 := volume_stationary_frame hu hinj hR heq
  have hrow (i : I) : 2 * M / 3 - M / (6 * θ i) ≤ uniformRow K (u i) ∧
      (uniformRow K (u i) = 2 * M / 3 - M / (6 * θ i) →
        ∀ᵐ x ∂(volume : Measure E), (∀ j, ⟪u j, x⟫ ≤ 1) → -1 ≤ ⟪u i, x⟫) := by
    have he : M / (6 * θ i) = M ^ 2 / (6 * volumeSection u R i 1) := by
      have hp' := hg i
      unfold θ
      field_simp
    have hs := uniform_section_scalar (volumeSection u R i) (fun _ => measureReal_nonneg)
      (volumeSection_measurable u R i) (volumeSection_pos hu hinj hR.1 i)
      (volumeSection_bounded hu R i) (volumeSection_support hu R i) (volumeSection_logConcave u hu R i)
    dsimp only at hs
    rw [volumeSection_mass hu hR.2.1 i, volumeSection_moment hu hR.2.1 i] at hs
    rw [he]
    exact ⟨hs.1, fun h => volumeSection_tail_zero hu hR.2.1 i (hs.2 h)⟩
  have hi (i : I) : IntegrableOn (fun x => ⟪u i, x⟫ ^ 2 + ⟪u i, x⟫) K volume :=
    (show Continuous (fun x => ⟪u i, x⟫ ^ 2 + ⟪u i, x⟫) by fun_prop).continuousOn.integrableOn_compact hc
  have hm : (∑ i, θ i * uniformRow K (u i)) ≤ d * M / 3 :=
    (sum_uniform_rows hi hframe.2.1 hframe.2.2).trans_le (volume_moment_upper hu hc heq)
  exact uniform_row_rigidity hu hθ hframe.1 hframe.2.2 hm (fun i => (hrow i).1) (fun i => (hrow i).2)

end GaussianOrthoplex
