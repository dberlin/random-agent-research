module

public import ExteriorConeMiddleChart
public import ExteriorConeSignedControl

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Middle
open Laurent.Z Laurent.Z.Bank SignedControl Real Set

variable {dR dt dT dx : ℕ} {s : Strip} {side : Bool} {d : Bank}
    {net : Net dR dt dT dx} {e : Errors}

/-- One physical input is used in all four channels. In particular the
axis is not a fifth independent coordinate of the control tensor. -/
def Approx (d : Bank) (s : Strip) (side : Bool) (e : Errors) (net : Net dR dt dT dx) : Prop :=
  ∀ {n : ℕ} {K : ℝ}, s.Covers n K → ∀ {u : ℂ}, ‖u‖ = 1 →
    u+u⁻¹ = 2*((82*(1/n)-1:ℝ):ℂ) → ∀ v : Decodes d 80 319 u,
    ∀ {T x : ℝ}, T ∈ Icc (0:ℝ) 1 → x ∈ Icc (left s) (rightCut s) →
    (side = true ↔ 0 ≤ x) → x ≠ axis n K T → ∀ p : Tensor.Point,
    Chart s side (√K) (1/n) T x p → net.Bounds e p (v.groupedOutputs s n K T x side)

theorem Approx.output (h : Approx d s side e net) (hc : Net.Checked s e net)
    {n : ℕ} {K : ℝ} (hs : s.Covers n K) : d.Output s n K side := by
  intro u hu he v T hT x hx hside hne
  obtain ⟨p,hp⟩ := exists_chart hs hT hx hside
  exact Net.safe hc (h hs hu he v hT hx hside hne p hp) hu he hs hne hside

end SphericalCovering.AngularLoss.Exterior.C16.Cone.Middle
