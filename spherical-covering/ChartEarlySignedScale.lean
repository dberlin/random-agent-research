module

public import ChartEarlySignedData
public import ChartHighRegularScale
import all ChartJetWeights

@[expose] public section
namespace SphericalCovering.ChartEarly.Signed.Window
open ChartMiddle ChartMiddle.Coupled ChartHighQuotient ChartQuotient Real
open ChartGaussian.Moments.Mass.Taylor ChartGaussian.Moments.Mass.Taylor.Grid
open ChartEarly.Concentration ChartEarly.Concentration.Jet
open JetBall (one has_one panel)
open ChartHighRegular (power_fits modelPower accepts_sound scaling scaled)

set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
set_option Elab.async false

def centerQ : ℚ := 503/4000
def slopeQ : ℚ := 7/10000
def offset := (centerQ-center 365 19)/radius 365 (center 365 19)
def source := JetBall.move 365 74 (center 365 19) (Jet.run 365 74 18 (load Odd.q18 Odd.n18) 1) offset
noncomputable def window := panel 365 74 centerQ (load q n)

private theorem left : Jet.check 41 (source false) q = true := by decide +kernel
private theorem right : Jet.check 41 (source true) n = true := by decide +kernel

private lemma previous : Chain 41 (panel 365 74 (center 365 18) (load Odd.q18 Odd.n18)) := by
  have active {m : ℕ} (hm : Active 41 m) : Active 45 m := ⟨hm.1.trans (by decide),hm.2⟩
  have ready {p : Panel} (h : p.Ready 45) : p.Ready 41 :=
    ⟨h.radius,fun m hm => h.valid m (active hm),fun j m hm => h.rows j m (active hm)⟩
  have restrict {p : Panel} (h : Chain 45 p) : Chain 41 p := by
    induction h with
    | start p hr hc hi => exact .start p (ready hr) hc (fun j m hm => hi j m (active hm))
    | step _ p hr z hz hc hp ih => exact .step ih p (ready hr) z hz hc (fun j m hm => hp j m (active hm))
  exact restrict Odd.stage18

theorem chain : Chain 41 window := by
  have hN : Root 365 := ⟨by decide,by decide⟩
  have ha : Active 365 41 := ⟨by decide,by decide⟩
  refine advance (z := offset) hN ha (run_chain (k := 1) hN ha previous (by decide))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro j m hm
  cases j
  · exact check_sound (s := source) (j := false) left hm
  · exact check_sound (s := source) (j := true) right hm

def width := slopeQ/radius 365 centerQ

def rawModel (m : ℕ) (j : Bool) :=
  ChartHighAnchor.evaluate (JetBall.column 365 74 centerQ (load q n j) m) width 74

def scaledModel (m : ℕ) :=
  let v := JetBall.Weights.invPi
  let slope := radius 365 centerQ*width
  modelPower (Model.affine ((rat ((1-centerQ)/2)).mul v) ((rat (-slope/2)).mul v)) ((41-m)/2)

lemma scaled_fits (m : ℕ) : (scaledModel m).Fits (scaling window width 41 m) := by
  apply power_fits
  apply Model.affine_at
  · have hv := (rat_at ((1-centerQ)/2)).mul JetBall.Weights.invPi_mem
    push_cast at hv
    rw [show (1-window.c)/(2*π) = (1-(centerQ:ℝ))/2*π⁻¹ by
      simp only [window,panel]; ring]
    exact hv
  · have hv := (rat_at (-(radius 365 centerQ*width)/2)).mul JetBall.Weights.invPi_mem
    rw [Rat.cast_div,Rat.cast_neg,Rat.cast_mul,Rat.cast_ofNat] at hv
    rw [show -(window.r*(width:ℝ))/(2*π) = -((radius 365 centerQ:ℝ)*(width:ℝ))/2*π⁻¹ by
      simp only [window,panel]; ring]
    exact hv

def normalized (m : ℕ) (j : Bool) :=
  let linked := if j then (rawModel m true).sub ((Compute.scalar m).mul (rawModel m false))
    else rawModel m false
  ((Compute.scalar (2^90)).mul (scaledModel m)).mul linked

lemma normalized_fits (m : ℕ) (j : Bool) :
    (normalized m j).Fits (scaled window width 41 (Ball.scalar (2^90)) m j) := by
  have h := Compute.scalar_fits (2^90)
  rw [Nat.cast_pow,Nat.cast_ofNat] at h
  apply (h.mul (scaled_fits m)).mul
  cases j
  · exact ChartHighAnchor.evaluate_fits _ _ _
  · exact (ChartHighAnchor.evaluate_fits _ _ _).sub
      ((Compute.scalar_fits m).mul (ChartHighAnchor.evaluate_fits _ _ _))

def bank : Bank := fun m j p => (data m j p).model
noncomputable def table : Table := fun m j p => (data m j p).ball
lemma fits : Coupled.Fits bank table := fun _ _ _ => Dyad.fits _

def prices := [35,37,39,41].all fun m => [false,true].all fun j =>
  ChartHighRegular.accepts (normalized m j) (bank m j [])

private theorem base_ok : prices = true := by
  apply List.all_eq_true.mpr
  intro m hm
  simp at hm
  rcases hm with rfl|rfl|rfl|rfl <;> decide +kernel

theorem base_has {m : ℕ} {z x : ℝ} (hz : |z| ≤ 1) (hm : m ∈ [35,37,39,41]) (j : Bool)
    (hx : (scaled window width 41 (Ball.scalar (2^90)) m j).Has z x) : (table m j []).Has z x :=
  accepts_sound hz (normalized_fits m j) (fits ..)
    (List.all_eq_true.mp (List.all_eq_true.mp base_ok m hm) j (by cases j <;> simp)) hx

def aModel := Model.affine (rat centerQ) (rat slopeQ)
noncomputable def aBall := Ball.affine (centerQ:ℝ) (slopeQ:ℝ)

def Accepted := Compute.accepts 41 bank aModel = true

theorem moments (h : Accepted) : Checked 41 table aBall :=
  Compute.checked fits (Model.affine_at (rat_at centerQ) (rat_at slopeQ)) h

end SphericalCovering.ChartEarly.Signed.Window
