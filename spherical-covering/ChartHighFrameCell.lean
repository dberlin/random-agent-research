module

public import ChartHighFrame101
public import ChartHighWitness101

@[expose] public section
noncomputable section
namespace SphericalCovering.ChartHighFrame101
open ChartGaussian.TestData ChartAdaptive ChartHighTree ChartFixed ChartMesh ChartShared
open ChartHighWitness101 (frame mesh mass)

open ChartGaussian.Moments.Mass.Taylor.JetBall

variable (psi : Enclosure) (order : ℕ) (path : PricePath 101 order (43/250))

lemma fits : Fits frame (hull psi) (band 101 18 18.46)
    ((data order path).c-|(data order path).v|) ((data order path).c+|(data order path).v|) := by
  constructor
  all_goals try apply ChartHighWide.Tracks.mk
  all_goals try apply Spans.mk
  all_goals norm_num [FixedBox.Contains,FixedBox.S,frame,hull,data,ChartHighDirect.reference,
    band,ChartRefine.mu,ChartDerivBox.grid]

lemma mass_at : mass.Contains (budget.mass (hull psi)) := by
  intro _
  have h := mass_bounds psi
  norm_num [mass,FixedBox.S] at h ⊢
  exact h

/-- The four signed meshes and their tails need no hypotheses on the
orthant price, the row tests, or the unused transverse price interval. -/
theorem tests : Tests 101 (hull psi) ((data order path).c-|(data order path).v|)
    ((data order path).c+|(data order path).v|) 18 18.46 (atGrid (-2637)) (budget.mass (hull psi))
    0.000053 0.02279 0.03922 0.002332 := by
  have h := Mesh.tests (w := mesh) (fits psi order path) (mass_at psi) (by norm_num) (by norm_num)
    (by decide) ChartHighWitness101.pass
  norm_num [mesh,Witness.error,FixedBox.S] at h ⊢
  exact h

def cell (bounds : (data order path).input.Quotients (hull psi))
    (rows : Rows 101 18 18.46 0.0005 costs 0 (Real.sqrt ((101:ℝ)-2))) : Cell 101 where
  grid := data order path
  I := hull psi
  p := budget
  q := costs
  lo := atGrid (-2637)
  l := 18
  U := 18.46
  δ := 0.0005
  eκ := 0.000053
  eL := 0.02279
  eT := 0.03922
  eJ := 0.002332
  pass := pass psi
  bounds := bounds
  ell := by norm_num [hull]
  lower := (left order path).ge
  upper := by rw [right order path]; norm_num
  loss := loss psi
  start := by norm_num [atGrid]
  components := components psi
  mesh := tests psi order path
  rows := rows

theorem checked (bounds : (data order path).input.Quotients (hull psi))
    (rows : Rows 101 18 18.46 0.0005 costs 0 (Real.sqrt ((101:ℝ)-2))) :
    ChartPartition.Checked 101 18 18.4 :=
  .whole (cell psi order path bounds rows) (left order path).le (right order path).ge

end SphericalCovering.ChartHighFrame101
