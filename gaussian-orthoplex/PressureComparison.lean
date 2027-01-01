module

public import PressureDomain
public import PressureContinuity
public import PressureSupport
public import PressureEnvelope
public import PressureRigidity

@[expose] public section
open MeasureTheory
open scoped RealInnerProductSpace

namespace GaussianOrthoplex

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin (2 * d)

/-- The analytic input required at a minimizing tuple: the ordinary derivative
for fixed normals, the scalar bounds, and the support consequence of equality. -/
def MinimizerMoments (μ : Measure E) (q φ : ℝ → ℝ) : Prop :=
  ∀ (u : I → E), (∀ i, ‖u i‖ = 1) → ∀ t : ℝ, 0 < t →
    (∀ v : I → E, (∀ i, ‖v i‖ = 1) →
      μ.real {x | ∀ i, ⟪u i, x⟫ ≤ t} ≤ μ.real {x | ∀ i, ⟪v i, x⟫ ≤ t}) →
    ∃ θ : I → ℝ, (∀ i, 0 < θ i) ∧
      HasDerivAt (fun s => μ.real {x | ∀ i, ⟪u i, x⟫ ≤ s})
        (μ.real {x | ∀ i, ⟪u i, x⟫ ≤ t} * ∑ i, θ i) t ∧
      (∀ i, (1 - 2 * t * φ t / q t) * (2 - φ t / (q t * θ i)) ≤ pressureRow u θ t i) ∧
      (∀ i, (1 - 2 * t * φ t / q t) * (2 - φ t / (q t * θ i)) = pressureRow u θ t i →
        ∀ᵐ x ∂μ, (∀ j, ⟪u j, x⟫ ≤ t) → -t ≤ ⟪u i, x⟫)

/-- Local moment-to-pressure comparison, compact global passage, and signed basis rigidity. -/
theorem comparison_of_minimizer_moments (μ : Measure E) [IsProbabilityMeasure μ]
    [Measure.IsOpenPosMeasure μ] {q φ : ℝ → ℝ}
    (hnull : ∀ v : E, ‖v‖ = 1 → ∀ t : ℝ, 0 < t → μ {x | ⟪v, x⟫ = t} = 0)
    (hq : ∀ t, 0 < t → 0 < q t) (hq1 : ∀ t, 0 < t → q t ≤ 1)
    (hq' : ∀ t, 0 < t → HasDerivAt q (2 * φ t) t)
    (hm : MinimizerMoments μ q φ)
    (hexact : ∀ u : I → E, IsSignedONB u → ∀ t : ℝ, 0 < t →
      μ.real {x | ∀ i, ⟪u i, x⟫ ≤ t} = q t ^ d)
    (u : I → E) (hu : ∀ i, ‖u i‖ = 1) (t : ℝ) (ht : 0 < t) :
    q t ^ d ≤ μ.real {x | ∀ i, ⟪u i, x⟫ ≤ t} ∧
    (μ.real {x | ∀ i, ⟪u i, x⟫ ≤ t} = q t ^ d ↔ IsSignedONB u) := by
  refine compact_ratio_comparison (F := fun (v : I → E) s => μ.real {x | ∀ i, ⟪v i, x⟫ ≤ s})
    (P := IsSignedONB) (isCompact_unit_tuples d) (pressure_probability_continuousOn μ hnull)
    (fun _ hv _ hs => pressure_probability_pos μ hv hs) hq hq1 hq' (pressure_uniform_tail μ)
    ?_ (fun v _ => hexact v) u hu t ht
  intro v hv s hs hmin
  obtain ⟨θ, hθ, hd, hrow, hsup⟩ := hm v hv s hs (isMinOn_iff.mp hmin)
  refine ⟨∑ i, θ i, hd, ?_⟩
  exact pressure_rigidity hs (hq s hs) rfl hv hθ hrow
    (fun i hi => antipode_of_support μ hv hs i (hsup i hi))

end GaussianOrthoplex
