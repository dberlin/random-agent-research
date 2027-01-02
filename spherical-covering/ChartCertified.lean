module

public import ChartAdaptive
public import ChartJetPrice

@[expose] public section
noncomputable section
namespace SphericalCovering.ChartMesh
open Real Set ChartIdent ChartConcentration ChartExitGrid ChartBudget ChartQuotient.Input
open ChartShared ChartProjection

variable {n : ℕ} {r : ℝ}

/-- One numerical chart. Only the mesh and the regular moment tests
inside `rows` vary with the regular parameter. -/
structure Cell (n : ℕ) where
  grid : ChartGaussian.Moments.Mass.Taylor.JetBall.CellData n
  I : Hull
  p : Budget
  q : ChartRadiusBox.Box
  lo : ℝ
  l : ℝ
  U : ℝ
  δ : ℝ
  eκ : ℝ
  eL : ℝ
  eT : ℝ
  eJ : ℝ
  pass : p.Pass n I
  bounds : grid.input.Quotients I
  ell : 0 < I.ell.lo
  lower : l ≤ grid.input.k-|grid.input.w|
  upper : grid.input.k+|grid.input.w|+n*δ ≤ U
  loss : shift n p I ≤ δ
  start : lo ≤ 2*l/n-1
  components : Components n I q p.e eκ eL eT eJ
  mesh : ChartAdaptive.Tests n I (grid.c-|grid.v|) (grid.c+|grid.v|) l U lo (p.mass I) eκ eL eT eJ
  rows : Rows n l U δ q 0 (√((n:ℝ)-2))

def Cell.d (a : Cell n) := a.grid.input

theorem Cell.inputs (a : Cell n) (hn : 46 ≤ n) (hu : n ≤ 365) {z : ℝ} (hz : |z| ≤ 1)
    (hK : capParameter n r = a.d.k+a.d.w*z) : ChartAssembly.Inputs n r := by
  have check : a.d.Check _ a.I := ⟨a.grid.ready hu,a.bounds⟩
  refine ChartShared.inputs hn a.pass check hz hK a.ell a.lower a.upper a.loss ?_ a.rows
  intro h ht _ he hf u hu
  have hx : a.I.Contains n h.t (capParameter n r) := by rw [ht,hK]; exact check.sound hz
  have hw : |a.d.w*z| ≤ |a.d.w| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hz
  have hlow : a.l ≤ capParameter n r := by
    rw [hK]
    exact a.lower.trans (by rw [sub_eq_add_neg]; exact add_le_add le_rfl (abs_le.mp hw).1)
  have hl : a.lo ≤ 2*cos r^2-1 := by
    have hp : 0 < (n:ℝ) := by positivity
    refine a.start.trans (sub_le_sub ?_ le_rfl)
    rw [div_le_iff₀ hp]
    unfold capParameter at hlow
    linarith only [hlow]
  have ht' : h.t ∈ Icc (a.d.c-|a.d.v|) (a.d.c+|a.d.v|) := by
    have h₁ : |a.d.v*z| ≤ |a.d.v| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hz
    constructor <;> linarith only [ht,(abs_le.mp h₁).1,(abs_le.mp h₁).2]
  apply Components.costs _ hx hf hl (a.mesh.charges hx ht' hu)
  rw [he]
  exact a.components

end SphericalCovering.ChartMesh
