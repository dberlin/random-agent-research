module

public import ExteriorCostGrid
public import ExteriorCostSeeds
public import ExteriorCostMoments
public import ExteriorCostUpper
public import ExteriorCostCandidates

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.FieldCost.Grid

/-- Each strip has just one signed polynomial cost test. The four suggested
inverses are checked by their equation defects, not by their construction. -/
def accept (s : Strip) : Bool :=
  let χ := abscissa s
  let t := reciprocal
  let a := Jet.seed₀ t χ
  let b := Jet.seed₁ t χ
  let r := radius t χ b (Candidates.radius s)
  let T := centerJet r b (Candidates.center s)
  let M := Jet.moments t χ a b (Candidates.denom s) Candidates.h
  decide (0 ≤ (Jet.source (Candidates.radius s)).lower) && Jet.checkBoth s r t T χ M

theorem accept_sound {s : Strip} (h : accept s) (τ x : ℝ) : Test s τ x ∧ Upper s τ x := by
  by_cases hcell : ∃ w u v ν, Cell s τ x w u v ν
  · obtain ⟨w,u,v,ν,hc⟩ := hcell
    exact of_cell hc
  · constructor <;> intro w u v ν hc <;> exact (hcell ⟨w,u,v,ν,hc⟩).elim
where
  of_cell {w u v ν : ℝ} (hc : Cell s τ x w u v ν) : Test s τ x ∧ Upper s τ x := by
    obtain ⟨hX,hY⟩ := domain hc
    have ht := holds_t s x τ
    have hx := holds_x s x τ
    simp only [accept,Bool.and_eq_true,decide_eq_true_eq] at h
    refine Jet.both_of_check hX hY ht hx ?_ h.2
    intro w' u' v' ν' h'
    have ha := h'.holds_seed₀ ht hx
    have hb := h'.holds_seed₁ ht hx
    have hr := holds_radius h' ht hx hb h.1
    exact ⟨hr,holds_center h' hr hb _,h'.holds_moments ht hx ha hb _ _⟩

end SphericalCovering.AngularLoss.Exterior.FieldCost.Grid
