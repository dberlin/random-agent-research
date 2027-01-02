module

public import ChartRectangles

@[expose] public section
noncomputable section
namespace SphericalCovering.ChartGaussian.Direct
open Module Graph Rect Real

variable {n : ℕ}

/-- The regular and raised moments depend only on the two quadratic forms.
The tested endpoint of the second moment is selected by the squared row sum. -/
structure Box.Scalar (B : Box n) (u r ε ρ χ : ℝ) : Prop where
  passes : B.Passes
  regular : Moments.Certified (fun f => Moments.RegularChecks f B.data.data u)
  nodes : ∀ j ≤ 24, ScalarNode B.data.grid n u r ε ρ j
  transverse : ∀ j ≤ 24, 0 ≤ B.data.grid.m j
  block : Moments.Certified (fun f => Moments.RaisedChecks f B.data u)
  radius : ε ≤ B.R
  interval : χ^2 ∈ Set.Icc B.left B.right

/-- Only surviving rectangles need a numerical box. The left endpoint `a`
of the displacement interval controls both signed entry cuts. -/
def Cells (n : ℕ) (u r ε ρ χ : ℝ) : Prop :=
  ∃ a ≤ ε, let μ := 1 - (u - 1) / (n-1 : ℝ)
           let gNeg := cut n χ a μ
           let gPos := cut n χ a (2*(1-cos r^2)-μ)
           ∀ (j : Cell) δ p, InCell j δ p → Feasible n δ p ρ →
             p ≤ 2 * max gNeg gPos ^ 2 → ∃ B : Box n,
               B.Scalar u r ε ρ χ ∧ SignedFits B δ p ρ gNeg gPos

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def CellTest (b : Basis (Fin n) ℝ E) (r : ℝ) :=
  let u := parameter b
  0 < epsilon b u → Cells n u r (epsilon b u) (rho (Z b u)) (chi b u)

theorem CellTest.box {b : Basis (Fin n) ℝ E} {r : ℝ} (h : CellTest b r)
    (hn : 4 ≤ n) (hk : 1 < capParameter n r) (hb : ∀ i, ‖b i‖ = 1)
    (hs : SignedCondition b r) : BoxTest b r := by
  intro he
  obtain ⟨a,ha,hc⟩ := h he
  have ax : ChartConcentration.Axis b (fun _ => 1) (1-(1-cos r^2)) := by
    rw [sub_sub_cancel]
    exact ChartConcentration.axis_signed hs
  obtain ⟨B,hB,h₃,h₄⟩ := cell_rows b hn hb he
    (fun B => B.Scalar (parameter b) r (epsilon b (parameter b)) (rho (Z b (parameter b)))
      (chi b (parameter b))) ha (sub_le_self _ (sq_nonneg _)) ax rfl hc
  obtain ⟨hu,hun⟩ := parameter_bounds b (by omega) hb hs
  have hr := Moments.regularInputs (by omega) (zero_lt_one.trans (hk.trans_le hu)) hun hB.regular.sound
  have hd := coercive_of_endpoints B.data.grid (n := n)
    (fun j hj => ⟨(hB.nodes j hj).1,(hB.nodes j hj).2.1⟩)
  have hblock := Moments.raisedInputs (by omega) hd hB.transverse hB.block.sound
  exact ⟨B,hB.passes,hr,hB.nodes,hblock,hB.radius,hB.interval,h₃,h₄⟩

end SphericalCovering.ChartGaussian.Direct
