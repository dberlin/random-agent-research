module

public import ChartEarlySharpPrice
public import ChartEarlyConcentrationJoins

@[expose] public section
namespace SphericalCovering.ChartEarly.Sharp.Band
open ChartGaussian.Moments.Mass.Taylor ChartGaussian.Moments.Mass.Taylor.Grid
open ChartGaussian.Moments.Mass.Taylor.JetBall Concentration Concentration.End Concentration.Jet

/-- Six one-sided endpoint bounds (units `10⁻³⁵`), slope and right price
(units `10⁻³`). The predecessor is evaluated at the larger dimension's
correlation, not at the predecessor's regular parameter. -/
structure Limits where
  x : ℕ
  y : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  slope : ℕ
  cap : ℕ

def limits : ℕ → Limits
  | 42 => ⟨413679665,740067557043,15479586924,22880709478973,411800979,737278252107,1098,1790376⟩
  | 43 => ⟨104046979,189758766000,3880777816,5875787425646,103565203,189026236072,1114,1825191⟩
  | 44 => ⟨26163830,48629264066,972865129,1507978283153,26040348,48437098311,1134,1860079⟩
  | _ => ⟨6577891,12455737711,243872548,386784725624,6546257,12405379584,1152,1895034⟩

def entry (n : ℕ) : ℚ := (2401/400-1)/((n:ℚ)-1)

def stepSize (N n : ℕ) : ℚ := (entry n-center N 19)/radius N (center N 19)

def entryPanel (N J : ℕ) (s : Starts) (n : ℕ) :=
  move N J (center N 19) (Jet.run N J 18 s 1) (stepSize N n)

def accept (N n : ℕ) := decide
  (0 ≤ entry n ∧ entry n ≤ 34/100 ∧ 0 ≤ stepSize N n ∧ stepSize N n ≤ 27/100)

lemma entry_chain {N J n m : ℕ} {s : Starts} (hn : Root N) (ha : Active N m)
    (h : Chain m (panel N J (center N 18) s)) (hr : accept N n = true) :
    Chain m (panel N J (entry n) (entryPanel N J s n)) := by
  obtain ⟨hl,hu,hz,hz'⟩ := of_decide_eq_true hr
  have prev := run_chain (k := 1) hn ha h (by decide)
  have hp := radius_pos hn (center_bounds hn (by decide : 19 ≤ 25)).1
  have he : entry n = center N 19 + radius N (center N 19)*stepSize N n := by
    rw [stepSize,mul_div_cancel₀ _ hp.ne',add_sub_cancel]
  exact advance hn ha prev hl hu hz hz' he (fun _ _ _ => ⟨le_rfl,le_rfl⟩)

def checks (n : ℕ) (l r : Starts) :=
  upper (l false n) (limits n).x && lower (l true n) (limits n).y &&
  lower (r false (n-2)) (limits n).a && upper (r true (n-2)) (limits n).b &&
  lower (r false n) (limits n).c && upper (r true n) (limits n).d

open ChartMiddle.Regular in
def evenChecks (n : ℕ) := checks n (entryPanel 364 89 (load q18 n18) n) (evenEndpoint n)

def oddChecks (n : ℕ) := checks n (entryPanel 365 74 (load Odd.q18 Odd.n18) n) (oddEndpoint n)

set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

theorem anchors42 : evenChecks 42 = true := by decide +kernel
theorem anchors43 : oddChecks 43 = true := by decide +kernel
theorem anchors44 : evenChecks 44 = true := by decide +kernel
theorem anchors45 : oddChecks 45 = true := by decide +kernel

end SphericalCovering.ChartEarly.Sharp.Band
