module

public import CountTrace
public import CountGaussian
public import CountSectionScalar
public import CountVolumeFrame
public import CountVolumeSectionMarginal
public import CountLaplace

@[expose] public section
open MeasureTheory Set
open scoped RealInnerProductSpace ENNReal

namespace GaussianOrthoplex.Count

variable {d m : ℕ} [NeZero d] [NeZero m]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin m

theorem volume_count (hd : 2 ≤ d) {u : I → E} (hu : ∀ i, ‖u i‖ = 1) :
    ENNReal.ofReal (volumeBenchmark d m) ≤ volume (polyhedron u (fun _ => 1)) :=
  weak_volume hu (gaussian_count hd hu)

omit [NeZero d] [NeZero m] in
private theorem count_volume_row {u : I → E} (hu : ∀ i, ‖u i‖ = 1) (hinj : Function.Injective u)
    {R : ℝ} (hR : ControlsTangent u R) (hp : 0 < volume.real (polyhedron u (fun _ => 1))) (i : I) :
    let K := polyhedron u (fun _ => 1)
    let M := volume.real K
    let θ := volumeSection u R i 1 / M
    2 * M / 3 - M / (6 * θ) ≤ uniformRow K (u i) ∧
    (uniformRow K (u i) = 2 * M / 3 - M / (6 * θ) → 2 * θ = 1) := by
  intro K M θ
  have hg : 0 < volumeSection u R i 1 := volumeSection_pos hu hinj hR.1 i 1 ⟨by norm_num, le_rfl⟩
  have hm : 0 < M := hp
  have he : M / (6 * θ) = M ^ 2 / (6 * volumeSection u R i 1) := by
    unfold θ
    field_simp
  have hs := uniform_section_scalar (volumeSection u R i) (fun _ => measureReal_nonneg)
    (volumeSection_measurable u R i) (volumeSection_pos hu hinj hR.1 i)
    (volumeSection_bounded hu R i) (volumeSection_support hu R i) (volumeSection_logConcave u hu R i)
  have hq := uniform_section_scalar_eq (volumeSection u R i) (fun _ => measureReal_nonneg)
    (volumeSection_measurable u R i) (volumeSection_pos hu hinj hR.1 i)
    (volumeSection_bounded hu R i) (volumeSection_support hu R i) (volumeSection_logConcave u hu R i)
  dsimp only at hs hq
  rw [volumeSection_mass hu hR.2.1 i, volumeSection_moment hu hR.2.1 i] at hs hq
  rw [he]
  refine ⟨hs.1, fun h => ?_⟩
  unfold θ
  rw [← mul_div_assoc]
  exact (div_eq_one_iff_eq hm.ne').mpr (hq h)

/-- The weak limiting volume bound becomes strict away from count `2*d` even though
strict inequalities at positive radii alone do not imply strictness of the limit. -/
theorem volume_strict (hd : 2 ≤ d) (hm : m ≠ 2 * d) {u : I → E} (hu : ∀ i, ‖u i‖ = 1) :
    ENNReal.ofReal (volumeBenchmark d m) < volume (polyhedron u (fun _ => 1)) := by
  refine lt_of_le_of_ne (volume_count hd hu) fun he => ?_
  let K := polyhedron u (fun _ => 1)
  have heq : volume K = ENNReal.ofReal (volumeBenchmark d m) := he.symm
  have hmin (w : I → E) (hw : ∀ i, ‖w i‖ = 1) : volume K ≤ volume {x | ∀ i, ⟪w i, x⟫ ≤ 1} :=
    heq.trans_le (volume_count hd hw)
  have hf : volume K ≠ ∞ := heq.trans_ne ENNReal.ofReal_ne_top
  have hpos : 0 < volume.real K := by
    rw [measureReal_def, heq, ENNReal.toReal_ofReal (volumeBenchmark_pos d m).le]
    exact volumeBenchmark_pos d m
  have hinj := minimizing_tuple_injective hd volume hu one_pos hf hmin
  have hb : Metric.closedBall 0 1 ⊆ K := by
    intro x hx i
    have h := (le_abs_self _).trans (abs_real_inner_le_norm (u i) x)
    rw [hu, one_mul] at h
    exact h.trans (mem_closedBall_zero_iff.mp hx)
  have hbd := inball_finite_volume_bounded one_pos hb hf
  have hclosed : IsClosed K := by
    unfold K polyhedron
    rw [ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_le (continuous_const.inner continuous_id) continuous_const
  obtain ⟨R, hR⟩ := exists_tangent_control hbd
  have hc : IsCompact K := (isCompact_closedBall (0 : E) R).of_isClosed_subset hclosed hR.2.1
  let θ (i : I) := volumeSection u R i 1 / volume.real K
  have hθ (i : I) : 0 < θ i :=
    div_pos (volumeSection_pos hu hinj hR.1 i 1 ⟨by norm_num, le_rfl⟩) hpos
  have hframe : (∑ i, θ i) = d ∧ (∀ x : E, (∑ i, θ i * ⟪u i, x⟫) = 0) ∧
      ∀ x : E, (∑ i, θ i * ⟪x, u i⟫ ^ 2) = ‖x‖ ^ 2 := volume_stationary_frame hu hinj hR hmin hpos
  have hi (i : I) : IntegrableOn (fun x => ⟪u i, x⟫ ^ 2 + ⟪u i, x⟫) K volume :=
    (show Continuous (fun x => ⟪u i, x⟫ ^ 2 + ⟪u i, x⟫) by fun_prop).continuousOn.integrableOn_compact hc
  have hupper : (∑ i, θ i * uniformRow K (u i)) ≤ d * (1 - z d m) * volume.real K / 3 :=
    (sum_uniform_rows hi hframe.2.1 hframe.2.2).trans_le (upper_moment hu (gaussian_count hd hu) hc heq)
  have hrow := count_volume_row hu hinj hR hpos
  exact hm (flat_count_trace hθ hframe.1 hupper (fun i => (hrow i).1) (fun i => (hrow i).2))

end GaussianOrthoplex.Count
