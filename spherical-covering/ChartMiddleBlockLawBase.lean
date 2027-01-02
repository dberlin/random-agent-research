module

public import ChartMiddleBlockLawData
public import ChartHighQuotientLocal
import all ChartJetWeights

@[expose] public section
namespace SphericalCovering.ChartMiddle.Block
open ChartGaussian.Moments ChartGaussian.Moments.Mass.Taylor
open ChartHighQuotient ChartQuotient ChartHighRegular Coupled
open Coupled.Pilot (panel startRows)

set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000

/-- The outer panels are translates of this one wider Taylor calculation.
All four dimensions of both chambers retain the *same* normalization. -/
def stretch : ℚ := (1/50)/Grid.radius 364 Pilot.center

private def ratio (m : ℕ) :=
  let slope := Grid.radius 364 Pilot.center * stretch
  let v := JetBall.Weights.invPi
  modelPower (Model.affine ((rat ((1-Pilot.center)/2)).mul v) ((rat (-slope/2)).mul v)) ((46-m)/2)

private lemma ratio_fits (m : ℕ) : (ratio m).Fits (scaling panel stretch 46 m) := by
  apply power_fits
  apply Model.affine_at
  · have hv := (rat_at ((1-Pilot.center)/2)).mul JetBall.Weights.invPi_mem
    rw [Rat.cast_div,Rat.cast_sub,Rat.cast_one,Rat.cast_ofNat] at hv
    rw [show (1-panel.c)/(2*Real.pi) = (1-(Pilot.center:ℝ))/2*Real.pi⁻¹ by
      simp only [panel,JetBall.panel]; ring]
    exact hv
  · have hv := (rat_at (-(Grid.radius 364 Pilot.center*stretch)/2)).mul JetBall.Weights.invPi_mem
    rw [Rat.cast_div,Rat.cast_neg,Rat.cast_mul,Rat.cast_ofNat] at hv
    rw [show -(panel.r*(stretch:ℝ))/(2*Real.pi) =
        -((Grid.radius 364 Pilot.center:ℝ)*(stretch:ℝ))/2*Real.pi⁻¹ by
      simp only [panel,JetBall.panel]; ring]
    exact hv

private def column (m : ℕ) (j : Bool) := ChartHighAnchor.evaluate
  (JetBall.column 364 89 Pilot.center (startRows j) m) stretch 89

private def scaledRow (m : ℕ) (j : Bool) :=
  let link := if j then (column m true).sub ((Compute.scalar m).mul (column m false)) else column m false
  ((Compute.scalar (2^114)).mul (ratio m)).mul link

private lemma scaled_fits (m : ℕ) (j : Bool) : (scaledRow m j).Fits
    (scaled panel stretch 46 (Ball.scalar (2^114)) m j) := by
  have hs := Compute.scalar_fits (2^114)
  rw [Nat.cast_pow,Nat.cast_ofNat] at hs
  have hx (j : Bool) : (column m j).Fits (rowBall (panel.d j m) 89 stretch) :=
    ChartHighAnchor.evaluate_fits _ _ _
  apply (hs.mul (ratio_fits m)).mul
  cases j
  · exact hx _
  · exact (hx _).sub ((Compute.scalar_fits m).mul (hx _))

private def baseTest (j : Bool) := [40,42,44,46].all fun m =>
  accepts (scaledRow m j) (broad m j).model

private theorem baseQ : baseTest false = true := by decide +kernel
private theorem baseN : baseTest true = true := by decide +kernel

lemma broad_ledger {z : ℝ} (hz : |z| ≤ 1) {P : Base → Prop}
    (h : ∀ F, ∀ c : ℝ, (∀ m, m ≤ 46 → 46 ≤ m+6 → m%2 = 46%2 → ∀ j,
      (broad m j).ball.Has z (c*F (1-coord panel stretch z) (coord panel stretch z) m j)) → P F) :
    Certified P := by
  refine ChartHighRegular.ledger (n := 46) (b := fun m j => (broad m j).ball)
    (τ := stretch) (P := panel) Regular.stage22 ⟨le_rfl,rfl⟩ hz ?_ ?_
    (by positivity : 0 < (2:ℝ)^114) (Ball.scalar_has _ _) ?_ (fun F => h F _)
  · exact_mod_cast (show |stretch| < 1 by decide +kernel)
  · intro m j
    unfold panel JetBall.panel JetBall.Column.decode JetBall.data
    dsimp only
    exact div_nonneg (by positivity) JetBall.pos.le
  · intro m hm hl hp j x hx
    have hj : baseTest j = true := by cases j; exact baseQ; exact baseN
    have ht : m ∈ [40,42,44,46] := by simp; omega
    exact accepts_sound hz (scaled_fits m j) (broad m j).fits (List.all_eq_true.mp hj _ ht) hx

end SphericalCovering.ChartMiddle.Block
