module

public import ChartEarlyWidePrice
public import ChartEarlyQuarterTests
import all ChartEarlyMeanWindow

@[expose] public section
namespace SphericalCovering.ChartEarly
open ChartGaussian ChartGaussian.Moments ChartGaussian.Moments.Mass ChartGaussian.Moments.Mass.Taylor
open ChartGaussian.Moments.Mass.Taylor.Grid ChartEarly.Concentration.Jet
open ChartQuotient ChartHighQuotient Set
open Wide (poly coefficients)

/-! A translated price panel uses exactly the mass checkpoint of a regular
window, but a larger width. Its residual is checked independently. -/
namespace PricePanel
open MeanWindow (Window centerQ windowStart panel)

structure Panel where
  win : Window
  width : ℚ

variable (s : Panel)

def place := 40*centerQ s.win-5
def span := 40*radius 365 (centerQ s.win)*s.width

def series (j : Bool) := ChartHighAnchor.evaluate
  (JetBall.column 365 74 (centerQ s.win) (windowStart s.win j) 41) s.width 74

def model : List ℚ → Model
  | [] => Model.scalar JetBall.zero
  | c :: cs => (Model.scalar (rat c)).add ((Model.affine (rat (place s)) (rat (span s))).mul (model cs))

def residual := ((model s coefficients).mul (series s false)).sub (series s true)

noncomputable section
variable {s} {z K : ℝ}

def ball (p : Panel) : List ℚ → Ball
  | [] => Ball.scalar 0
  | c :: cs => (Ball.scalar c).add ((Ball.affine (place p) (span p)).mul (ball p cs))

private lemma fits (s : Panel) (cs : List ℚ) : (model s cs).Fits (ball s cs) := by
  induction cs with
  | nil => exact Model.scalar_at JetBall.has_zero
  | cons c cs ih =>
    exact (Model.scalar_at (rat_at c)).add ((Model.affine_at (rat_at _) (rat_at _)).mul ih)

private lemma has (s : Panel) (hz : |z| ≤ 1) (cs : List ℚ) :
    (ball s cs).Has z (poly ((place s:ℝ)+span s*z) cs) := by
  induction cs with
  | nil => exact Ball.scalar_has _ _
  | cons c cs ih => exact (Ball.scalar_has _ _).add ((Ball.affine_has _ _ _).mul ih hz)

private lemma row (hs : Chain 41 (panel s.win)) (ht : |(s.width:ℝ)| < 1) (hz : |z| ≤ 1) (j : Bool) :
    ∃ d : Ball, (series s j).Fits d ∧
      d.Has z (X 41 j ((panel s.win).c+(panel s.win).r*((s.width:ℝ)*z))) := by
  have hx : |(s.width:ℝ)*z| < 1 := by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hz).trans_lt ht
  have hh := hs.sound (show Active 41 41 from ⟨le_rfl,rfl⟩) hx j
  refine ⟨_,ChartHighAnchor.evaluate_fits _ _ _,?_⟩
  exact rowBall_has (d := (panel s.win).d j 41) (div_nonneg (Nat.cast_nonneg _) JetBall.pos.le) ht hz hh

theorem price (hi : MeanWindow.InRange s.win) (ok : MeanWindow.Accepted s.win)
    (hw : |(s.width:ℝ)| < 1) (hp : 0 < (span s:ℝ)) (hr : le JetBall.zero (residual s).lower = true)
    (hk : K ∈ Ioo (1:ℝ) 41) (hm : K-6 ∈ Icc ((place s:ℝ)-span s) ((place s:ℝ)+span s)) :
    regularPrice 41 K ≤ poly (K-6) coefficients := by
  let z := (K-6-place s)/span s
  have hz : |z| ≤ 1 := by
    unfold z; rw [abs_le,le_div_iff₀ hp,div_le_iff₀ hp]
    constructor <;> linarith only [hm.1,hm.2]
  let t := (panel s.win).c+(panel s.win).r*((s.width:ℝ)*z)
  have hx : K-6 = (place s:ℝ)+span s*z := by unfold z; rw [mul_div_cancel₀ _ hp.ne']; ring
  have hb : Mass.B 41 t = K := by
    simp only [t,panel,JetBall.panel,Mass.B,Nat.cast_ofNat]
    unfold place span at hx
    push_cast at hx; linarith only [hx]
  have ht : t ∈ Ioo (0:ℝ) 1 := by
    norm_num [Mass.B] at hb; constructor <;> linarith only [hb,hk.1,hk.2]
  have chain := MeanWindow.chain hi ok
  obtain ⟨A,hA,ha⟩ := row chain hw hz false
  obtain ⟨C,hC,hc⟩ := row chain hw hz true
  have h := ((has s hz coefficients).mul ha hz).sub hc
  have e := le_at JetBall.has_zero (((fits s coefficients).mul hA).sub hC).lower hr
  have hs := e.trans (h.bounds hz (show z = (-1+1)/2+(1- -1)/2*z by ring)).1
  obtain ⟨hpos,he⟩ := Sharp.ratio (by decide : 1 < 41) ht
  rw [hb] at he
  rw [← he,Sharp.price,div_le_iff₀ hpos,hx]
  exact sub_nonneg.mp hs

end
end PricePanel

namespace Quarter
open PricePanel

def quotePanel : PricePanel.Panel := ⟨window 1,31/1000⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
theorem checked : le JetBall.zero (residual quotePanel).lower = true := by decide +kernel

lemma covers : 0 < span quotePanel ∧ place quotePanel-span quotePanel ≤ 1/4 ∧
    1/2 ≤ place quotePanel+span quotePanel := by decide +kernel

theorem price {K : ℝ} (ok : MeanWindow.Accepted (window 1)) (hk : K ∈ Icc (25/4:ℝ) (13/2)) :
    regularPrice 41 K ≤ poly (K-6) coefficients := by
  have hp := Rat.cast_pos (K := ℝ) |>.mpr covers.1
  have hl := Rat.cast_le (K := ℝ) |>.mpr covers.2.1
  have hu := Rat.cast_le (K := ℝ) |>.mpr covers.2.2
  push_cast at hl hu
  refine PricePanel.price (s := quotePanel) (inRange (by decide : 1 < 6)) ok
    (by norm_num [quotePanel]) hp checked ?_ ?_
  · constructor <;> linarith only [hk.1,hk.2]
  constructor <;> linarith only [hk.1,hk.2,hl,hu]

end Quarter
end SphericalCovering.ChartEarly
