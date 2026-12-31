module

public import BallComparison
public import PachTheoremEight

@[expose] public section
noncomputable section
namespace PachSelection.BallSection
open PolarComparison

/-- Theorem 8 with the transverse comparison discharged. -/
theorem spherical {m : ℕ} (hm : 0 < m) (p : ℝ)
    (feasible : ∃ C : Cone m, Simplicial C ∧ angle (dual C) = p) :
    ∃ R : Cone m, RegularSimplex R ∧ angle (dual R) = p ∧
      ∀ C : Cone m, Simplicial C → angle (dual C) = p →
        angle C ≤ angle R ∧ (angle C = angle R ↔ Congruent C R) :=
  theorem8 hm (fun _ => fejes_toth hm) p feasible

end PachSelection.BallSection
