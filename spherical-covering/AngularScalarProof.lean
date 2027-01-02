module

public import AngularRootScalarFit
public import AngularMiddleProof.Scalars

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.MiddleTicks
open IntegerMatrix Set

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem checks : Scalar.passes (Scalar.packet 1) n ∧ Scalar.passes (Scalar.packet 0) wPos ∧
    Scalar.passes Scalar.negativePacket wNeg := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

/-- The two scalar inputs to `Tables.Fits`, including both choices of the
weight at the shared boundary. No feasibility or time restriction is needed. -/
theorem scalar_fits (T : ℝ) {x : ℝ} (hx : x ∈ Icc (-3.5:ℝ) 3.5) :
    |angularN 46 x - Transform.eval 88 124 (coeff₁ den n) T (x/3.5)| ≤ 1e-6 ∧
    ∀ b : Box, Transform.eval 88 124 (coeff₁ den (if b = .positive then wPos else wNeg)) T (x/3.5) -
      1e-6 ≤ b.weight x := by
  obtain ⟨hn,hp,hm⟩ := checks
  refine ⟨Scalar.retained_fit hn T hx,?_⟩
  intro b
  unfold Box.weight
  split
  · exact Scalar.positive_fit hp T hx
  · exact Scalar.negative_fit hm T hx

end SphericalCovering.AngularLoss.AngularRoot.Cell.MiddleTicks
