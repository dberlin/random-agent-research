module

public import PachCapHull
public import PachGramVolume

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Finset WithLp Metric MeasureTheory
open scoped Pointwise

structure Stable {d : ℕ} {Ω : Type} [Fintype Ω] (X : Ω → Fin d → ℝ) (p : Ω → ℝ) (r : ℝ) where
  I : Type
  fin : Fintype I
  ne : Nonempty I
  A : I → EuclideanSpace ℝ (Fin d)
  ν : I → Ω → ℝ
  L : I → ℝ
  V : ℝ
  nn : ∀ i j, 0 ≤ ν i j
  total : ∀ i, ∑ j, ν i j = 1
  support : ∀ i j, 0 < ν i j → ‖toLp 2 (X j)-A i‖ ≤ r
  lnn : ∀ i, 0 ≤ L i
  dom : letI := fin; ∀ j, ∑ i, L i * ν i j ≤ p j
  kept : letI := fin; 1-1/(d:ℝ)^10 ≤ ∑ i, L i
  density : ∀ i j, ν i j * (ballKappa d * r^d) ≤ (d:ℝ)^12 * V * p j
  stable : ∀ S : Finset Ω, (∀ j, (∃ i, 0 < ν i j) → j ∈ S) →
    V ≤ 2*volume.real (capHull X S + closedBall 0 r)

end PachSelection.Refine
