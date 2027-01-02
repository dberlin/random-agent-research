module

public import ExteriorConeIntegerElevation
public import ExteriorConeMiddleOutput

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Middle
open Laurent.Z Laurent.Z.Bank SignedControl Tensor Set Real

variable {dR dt dT dx : ℕ} {s : Strip} {side : Bool} {d : Bank}
    {net head : Net dR dt dT dx} {e : Errors}

/-- The allowances apply after restricting to the indicated half-interval.
No independent extremization of the four signed channels is required. -/
structure Deviation (head : Net dR dt dT dx) (p : Tensor.Point) (o : SignedOutputs) (e : Errors) : Prop where
  A : |chebSum p (head.headTicks Control.A) - o.A| + o.loss + 0.0021 ≤ ticks e.A
  J : |chebSum p (head.headTicks Control.J) - o.J| + o.charge + 0.0021 ≤ ticks e.J
  V : |chebSum p (head.headTicks Control.V) - o.V| + 0.0001 ≤ ticks e.V
  W : |chebSum p (head.headTicks Control.W) - o.W| + 0.0001 ≤ ticks e.W

theorem Deviation.bounds {p : Tensor.Point} {o : SignedOutputs} (h : Deviation head p o e)
    (ht : Transformed dR dt dT dx head net) : Net.Bounds e net p o := by
  constructor
  · rw [ht.eval_A]; exact h.A
  · rw [ht.eval_J]; exact h.J
  · rw [ht.eval_V]; exact h.V
  · rw [ht.eval_W]; exact h.W

def Encloses (d : Bank) (s : Strip) (side : Bool) (e : Errors) (head : Net dR dt dT dx) : Prop :=
  ∀ {n : ℕ} {K : ℝ}, s.Covers n K → ∀ {u : ℂ}, ‖u‖ = 1 →
    u+u⁻¹ = 2*((82*(1/n)-1:ℝ):ℂ) → ∀ v : Decodes d 80 319 u,
    ∀ {T x : ℝ}, T ∈ Icc (0:ℝ) 1 → x ∈ Icc (left s) (rightCut s) →
    (side = true ↔ 0 ≤ x) → x ≠ axis n K T → ∀ p : Tensor.Point,
    Chart s side (√K) (1/n) T x p → Deviation head p (v.groupedOutputs s n K T x side) e

theorem Encloses.output (h : Encloses d s side e head) (ht : Transformed dR dt dT dx head net)
    (hc : Net.Checked s e net) {n : ℕ} {K : ℝ} (hs : s.Covers n K) : d.Output s n K side := by
  refine Approx.output ?_ hc hs
  intro n K hs u hu he v T x hT hx hside hne p hp
  exact (h hs hu he v hT hx hside hne p hp).bounds ht

end SphericalCovering.AngularLoss.Exterior.C16.Cone.Middle
