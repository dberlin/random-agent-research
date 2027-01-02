module

public import AngularRootExitStream

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Scalar
open Expansion Exterior.C14 ChartGaussian.Moments.Mass.Taylor
open ChartHighQuotient (rat rat_at)

/-- Scalar channels use the same normalized recurrence as the off-axis
moments, but only the first 125 powers are stored in the lattice. -/
noncomputable def terms (d i : ℕ) := if i < 1122 then coef 46 d 0 i * (3.5:ℝ)^i else 0

def packet (d : ℕ) := exitMomentStream d 0 125

lemma packet_has {d : ℕ} (hd : d ≤ 1) : (packet d).Has (terms d) :=
  exitMomentStream_has (d := d) (j := 0) (count := 125) (by omega) (by decide) (by decide) (by decide)

noncomputable def negative (i : ℕ) :=
  (if i = 0 then (267:ℝ)/100*(5/(1-1/46)) else 0) +
    (-(5607/100)) * (if 1 ≤ i then terms 1 (i-1) else 0) + -(terms 0 i)

def negativePacket :=
  let constant := Stream.cons (rat (267/100*(5/(1-1/46)))) (.constant JetBall.zero)
  (constant.add (((packet 1).pad 1).mul (rat (-(5607/100))))).add (packet 0).neg

lemma negative_has : negativePacket.Has negative := by
  have h : (Stream.cons (rat (267/100*(5/(1-1/46)))) (.constant JetBall.zero)).Has
      (fun i => if i = 0 then (267:ℝ)/100*(5/(1-1/46)) else 0) := by
    intro i
    cases i with
    | zero =>
      have hc := rat_at (267/100*(5/(1-1/46)))
      push_cast at hc
      exact hc
    | succ i => exact JetBall.has_zero
  have hc := rat_at (-(5607/100))
  push_cast at hc
  exact (h.add (((packet_has (le_refl 1)).pad 1).mul hc)).add (packet_has (Nat.zero_le 1)).neg

end SphericalCovering.AngularLoss.AngularRoot.Cell.Scalar
