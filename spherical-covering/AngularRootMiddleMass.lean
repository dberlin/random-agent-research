module

public import AngularRootMiddleMassBounds
public import AngularRootMajorant

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell
open Real Set SignedTangent Exterior.Axis Exterior.C16.Cone

local notation "I" => Icc (-3.5 : ℝ) 3.5
variable {x r : ℝ}

private def Bounded (F : ℝ → ℝ) (x : ℝ) : Prop :=
  (DifferentiableAt ℝ F x ∧ |deriv F x| ≤ 1000000) ∧
    (DifferentiableAt ℝ (deriv F) x ∧ |deriv (deriv F) x| ≤ 1000000)

private lemma ordinary (x : ℝ) (hx : x ∈ I) : Bounded (angularM 46) x := by
  refine middle_ode (m := 45) (by norm_num) ?_ hx (mass_majorant hx).1
  intro y hy
  have h := mass_eq (n := 46) (by norm_num) hy
  norm_num at h ⊢
  exact h

private lemma retained (x : ℝ) (hx : x ∈ I) : Bounded (angularN 46) x := by
  refine middle_ode (m := 46) (by norm_num) ?_ hx (mass_majorant hx).2
  intro y hy
  rw [retained_eq (by norm_num) hy]
  norm_num

theorem middleDerivM (hx : x ∈ I) : |deriv (angularM 46) x| ≤ 1000000 := (ordinary x hx).1.2

theorem middleDerivN (hx : x ∈ I) : |deriv (angularN 46) x| ≤ 1000000 := (retained x hx).1.2

theorem middleDiffM (hr : r ∈ I) (hx : x ∈ I) (hne : x ≠ r) :
    |diffAt r (angularM 46) x| ≤ 1000000 :=
  (middle_secants (B := 1000000) (by norm_num) ordinary hr hx hne).1

theorem middleDiffN (hr : r ∈ I) (hx : x ∈ I) (hne : x ≠ r) :
    |diffAt r (angularN 46) x| ≤ 1000000 :=
  (middle_secants (B := 1000000) (by norm_num) retained hr hx hne).1

theorem middleDiffMM (hr : r ∈ I) (hx : x ∈ I) (hne : x ≠ r) :
    |diffAt r (diffAt r (angularM 46)) x| ≤ 1000000 :=
  (middle_secants (B := 1000000) (by norm_num) ordinary hr hx hne).2

end SphericalCovering.AngularLoss.AngularRoot.Cell
