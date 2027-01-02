module

public import AngularRootCompile
public import AngularRootExitStream
public import AngularRootPowers

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Expansion
open Finset ChartGaussian.Moments.Mass.Taylor

/-- Collect one power of T at a time. The root power and field coefficient
are multiplied once per moment, before scaling the entire stream. -/
def exitPowers (h : List ℤ) (u v a : ℕ) : Stream :=
  Stream.sum (fun j =>
    let weight := (coeff h (a+j)).mul ((power j).times ((a+j).choose j))
    (exitMoment (a+u) (j+v)).mul weight) (31-a)

lemma exitPowers_has (h : List ℤ) {u v : ℕ} (huv : u+v ≤ 1) (a : ℕ) :
    (exitPowers h u v a).Has (OffAxis.powers (coefficients h) u v a) := by
  apply Stream.sum_has
  intro j hj
  have hj' := mem_range.mp hj
  have hm := exitMoment_has (by omega : a+u ≤ 31) (by omega : j+v ≤ 31)
  rw [show a+u+(j+v) = a+j+u+v by omega] at hm
  have hp := (power_at j).times ((a+j).choose j)
  rw [mul_comm] at hp
  exact hm.mul ((JetBall.has_fraction _ (by decide : 0 < scale)).mul hp)

end SphericalCovering.AngularLoss.AngularRoot.Cell.Expansion
