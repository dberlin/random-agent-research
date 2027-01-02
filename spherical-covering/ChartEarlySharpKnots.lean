module

public import ChartEarlyRaisedPanel

@[expose] public section
namespace SphericalCovering.ChartEarly.Sharp
open Real Set ChartGaussian ChartGaussian.Direct ChartGaussian.Moments

/-- The final five knots use the same rank-one bound. Their row-sum
endpoint remains exactly `2401/400`; only the other endpoint decreases. -/
def knot (j : ℕ) : ℚ × ℚ :=
  if 20 ≤ j then (0,2401/16400) else
    let t := if j ≤ 16 then (j:ℚ)/32 else ((j:ℚ)-8)/16
    ((1-t)*(13999/16000),(1-t)*(1-13999/16000)+t*(2401/16400))

variable {j : ℕ}

theorem knot_rank (hj : 20 ≤ j) (_ : j ≤ 24) : knot j = (0,2401/16400) := by
  simp [knot,hj]

theorem knot_pos (hj : 1 ≤ j) (hu : j ≤ 19) : 0 < (knot j).1 ∧ 0 < (knot j).2 := by
  interval_cases j <;> decide +kernel

theorem knot_cut (hj : 1 ≤ j) (hu : j ≤ 19) :
    (knot j).2/((knot j).1+(knot j).2) ≤ 34/100 := by
  interval_cases j <;> decide +kernel

noncomputable section

def openGrid (u : ℝ) : Grid where
  m j := if j = 0 then 1-off 41 u else (knot j).1
  a j := if j = 0 then off 41 u else (knot j).2

theorem pair_zero (u : ℝ) :
    ((openGrid u).m 0,(openGrid u).a 0) = (1-off 41 u,off 41 u) := by simp [openGrid]

theorem pair_knot (u : ℝ) (hj : 1 ≤ j) (_ : j ≤ 24) :
    ((openGrid u).m j,(openGrid u).a j) = ((↑(knot j).1:ℝ),(↑(knot j).2:ℝ)) := by
  simp [openGrid,show j ≠ 0 by omega]

lemma knot_at (j : ℕ) : knot j = RaisedPanel.knot (2401/400) j := by
  norm_num [knot,RaisedPanel.knot,RaisedPanel.time]

lemma grid_at (u : ℝ) : openGrid u = RaisedPanel.openGrid (2401/400) u := by
  simp only [openGrid,RaisedPanel.openGrid,knot_at]

/-- The cap-projection bound makes the grid independent of both the
row norm and the displacement, including on the rank-one segment. -/
theorem openNodes {r u ρ ε : ℝ} (hK : 2401/400 ≤ capParameter 41 r)
    (hu : capParameter 41 r ≤ u) (hun : u < 41) :
    (∀ j ≤ 24, ScalarNode (openGrid u) 41 u r ε ρ j) ∧ (∀ j ≤ 24, 0 ≤ (openGrid u).m j) := by
  rw [grid_at]
  exact RaisedPanel.openNodes _ (by norm_num) (by simpa using hK) hu hun

theorem firstNodesWide {r u ρ ε : ℝ} (hK : capParameter 41 r ∈ Icc (2401/400:ℝ) (4803/800))
    (hu : u ∈ Icc (capParameter 41 r) 6.057) (_ : ρ ∈ Icc (0:ℝ) 2.1) (_ : ε ∈ Icc (0:ℝ) 1.18) :
    (∀ j ≤ 24, ScalarNode (openGrid u) 41 u r ε ρ j) ∧ (∀ j ≤ 24, 0 ≤ (openGrid u).m j) :=
  openNodes hK.1 hu.1 (by linarith only [hu.2])

end
end SphericalCovering.ChartEarly.Sharp
