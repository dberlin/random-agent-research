module

public import ChartHighRegularJet
public import ChartHighRegularMass
import all ChartJetWeights

@[expose] public section
namespace SphericalCovering.ChartHighRegular
open ChartGaussian.Moments.Mass.Taylor ChartQuotient ChartHighQuotient Real
open JetBall (zero one has_zero has_one)

/-- Charge the complete residual, including the discarded high coefficients,
to the error budget of the compact target polynomial. -/
def accepts (a b : Model) := ChartHighQuotient.le (a.sub ⟨b.poly,zero⟩).upper b.err

lemma accepts_sound {z x : ℝ} {a b : Model} {A B : Ball} (hz : |z| ≤ 1)
    (ha : a.Fits A) (hb : b.Fits B) (hw : accepts a b = true) (hx : A.Has z x) : B.Has z x := by
  have h : (Model.mk b.poly zero).Fits (Ball.exactPoly B.poly) := ⟨hb.poly,has_zero⟩
  have hh := le_at (ha.sub h).upper hb.err hw
  have he : (Ball.exactPoly B.poly).Has z (B.poly.eval z) := by simp [Ball.exactPoly,Ball.Has]
  exact ((hx.sub he).bounds hz (by norm_num : z = ((-1:ℝ)+1)/2+(1-(-1:ℝ))/2*z)).2.trans hh

def modelPower (v : Model) : ℕ → Model
  | 0 => Model.scalar one
  | i+1 => (modelPower v i).mul v

lemma power_fits {v : Model} {V : Ball} (hv : v.Fits V) (i : ℕ) :
    (modelPower v i).Fits (power V i) := by
  induction i with
  | zero => exact Model.scalar_at has_one
  | succ i ih => exact ih.mul hv

/-- The weight approximately compensates for the rapidly decreasing density.
It is common to all dimensions and both chambers, so cancels from every ratio. -/
noncomputable def multiplier :=
  (Ball.scalar (2^290)).mul (power (Ball.affine 1 (19/200)) 8)

def multiplierModel :=
  (Model.scalar (one.times (2^290))).mul (modelPower (Model.affine one (rat (19/200))) 8)

lemma multiplier_fits : multiplierModel.Fits multiplier := by
  have hp : (one.times (2^290)).Has (2^290) := by
    have h (v : ℕ) : (one.times v).Has v := by simpa only [one_mul] using has_one.times v
    have h₂ := h ((2:ℕ)^(290:ℕ))
    rw [Nat.cast_pow,Nat.cast_ofNat] at h₂
    exact h₂
  have hq : (rat (19/200)).Has (19/200) := by
    simpa only [Rat.cast_div,Rat.cast_ofNat] using rat_at (19/200)
  exact (Model.scalar_at hp).mul (power_fits (Model.affine_at has_one hq) 8)

lemma multiplier_at {z : ℝ} (hz : |z| ≤ 1) :
    multiplier.Has z (2^290*(1+19/200*z)^8) :=
  (Ball.scalar_has _ _).mul (power_has hz (Ball.affine_has _ _ _) _) hz

def scaledModel (m : ℕ) :=
  let slope := Grid.radius 365 (43/250)*width
  let v := JetBall.Weights.invPi
  modelPower (Model.affine ((rat ((1-43/250)/2)).mul v) ((rat (-slope/2)).mul v)) ((101-m)/2)

lemma scaled_fits (m : ℕ) : (scaledModel m).Fits (scaling regularPanel width 101 m) := by
  apply power_fits
  apply Model.affine_at
  · have hv := (rat_at ((1-43/250)/2)).mul JetBall.Weights.invPi_mem
    push_cast at hv
    rw [show (1-regularPanel.c)/(2*π) = (1-(43:ℝ)/250)/2*π⁻¹ by
      simp only [regularPanel,JetBall.panel,Rat.cast_div,Rat.cast_ofNat]; ring]
    exact hv
  · have hv := (rat_at (-(Grid.radius 365 (43/250)*width)/2)).mul JetBall.Weights.invPi_mem
    rw [Rat.cast_div,Rat.cast_neg,Rat.cast_mul,Rat.cast_ofNat] at hv
    rw [show -(regularPanel.r*(width:ℝ))/(2*π) =
        -((Grid.radius 365 (43/250):ℝ)*(width:ℝ))/2*π⁻¹ by
      simp only [regularPanel,JetBall.panel]; ring]
    exact hv

def linkedModel (m : ℕ) (j : Bool) :=
  if j then (raw m true).sub ((Model.scalar (one.times m)).mul (raw m false)) else raw m false

def normalized (m : ℕ) (j : Bool) :=
  (multiplierModel.mul (scaledModel m)).mul (linkedModel m j)

lemma normalized_fits {m : ℕ} (hm : m ∈ [95,97,99,101]) (j : Bool) :
    (normalized m j).Fits (scaled regularPanel width 101 multiplier m j) := by
  have hv : (one.times m).Has m := by simpa only [one_mul] using has_one.times m
  apply (multiplier_fits.mul (scaled_fits m)).mul
  cases j
  · exact raw_fits hm false
  · exact (raw_fits hm true).sub ((Model.scalar_at hv).mul (raw_fits hm false))

end SphericalCovering.ChartHighRegular
