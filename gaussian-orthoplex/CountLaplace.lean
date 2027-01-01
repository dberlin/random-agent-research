module

public import CountMomentLimit
public import CountTail
public import VolumeBounded

@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal

namespace GaussianOrthoplex.Count

variable {d m : ℕ} [NeZero d] [NeZero m]
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem compact_bounds {u : Fin m → E}
    (h : ∀ t : ℝ, 0 < t → benchmark d m t ≤ (stdGaussian E).real {x | ∀ i, ⟪u i, x⟫ ≤ t})
    (hc : IsCompact {x | ∀ i, ⟪u i, x⟫ ≤ (1 : ℝ)}) :
    let K := {x | ∀ i, ⟪u i, x⟫ ≤ (1 : ℝ)}
    volumeBenchmark d m ≤ volume.real K ∧
      (volume.real K = volumeBenchmark d m →
        (∫ x in K, ‖x‖ ^ 2) ≤ d * (1 - z d m) * volume.real K / 3) :=
  compact_shifted_bound hc (laplaceBenchmark_deriv (J_sqrt_two_deriv z_gt_neg_one)) (radial_lower h)

/-- The volume bound also covers unbounded tangent polyhedra. -/
theorem weak_volume {u : Fin m → E} (hu : ∀ i, ‖u i‖ = 1)
    (h : ∀ t : ℝ, 0 < t → benchmark d m t ≤ (stdGaussian E).real {x | ∀ i, ⟪u i, x⟫ ≤ t}) :
    ENNReal.ofReal (volumeBenchmark d m) ≤ volume {x | ∀ i, ⟪u i, x⟫ ≤ (1 : ℝ)} := by
  let K := polyhedron u (fun _ => 1)
  change ENNReal.ofReal (volumeBenchmark d m) ≤ volume K
  by_cases hf : volume K = ∞
  · rw [hf]; exact le_top
  have hb : Metric.closedBall 0 1 ⊆ K := by
    intro x hx i
    have hle := (le_abs_self _).trans (abs_real_inner_le_norm (u i) x)
    rw [hu, one_mul] at hle
    exact hle.trans (mem_closedBall_zero_iff.mp hx)
  have hbd := inball_finite_volume_bounded one_pos hb hf
  have hclosed : IsClosed K := by
    unfold K polyhedron
    rw [ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_le (continuous_const.inner continuous_id) continuous_const
  have hc : IsCompact K := Metric.isCompact_of_isClosed_isBounded hclosed hbd
  exact (ENNReal.ofReal_le_ofReal (compact_bounds h hc).1).trans_eq (ENNReal.ofReal_toReal hf)

/-- At a volume equality the inverse-scale derivative forces the shifted upper moment. -/
theorem upper_moment {u : Fin m → E} (_hu : ∀ i, ‖u i‖ = 1)
    (h : ∀ t : ℝ, 0 < t → benchmark d m t ≤ (stdGaussian E).real {x | ∀ i, ⟪u i, x⟫ ≤ t})
    (hc : IsCompact {x | ∀ i, ⟪u i, x⟫ ≤ (1 : ℝ)})
    (heq : volume {x | ∀ i, ⟪u i, x⟫ ≤ (1 : ℝ)} = ENNReal.ofReal (volumeBenchmark d m)) :
    (∫ x in {y | ∀ i, ⟪u i, y⟫ ≤ (1 : ℝ)}, ‖x‖ ^ 2) ≤
      d * (1 - z d m) * volume.real {x | ∀ i, ⟪u i, x⟫ ≤ (1 : ℝ)} / 3 := by
  apply (compact_bounds h hc).2
  rw [measureReal_def, heq, ENNReal.toReal_ofReal (volumeBenchmark_pos d m).le]

end GaussianOrthoplex.Count
