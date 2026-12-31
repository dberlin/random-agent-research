module

public import PolarRange
public import BallConsequences

@[expose] public section
noncomputable section
namespace PachSelection.PolarComparison
open Set
variable {m : ℕ}

/-- Exact domain of the fixed-dual-angle problem, in dimension `m+1`. -/
theorem dual_range (hm : 0 < m) (p : ℝ) :
    (∃ C : Cone m, Simplicial C ∧ angle (dual C) = p) ↔ p ∈ Ioo (0:ℝ) (1/2) := by
  rw [← profile_range hm]
  constructor
  · rintro ⟨C,hC,rfl⟩
    obtain ⟨s,hs,he,_⟩ := simplicial_comparison hm (fun _ => BallSection.fejes_toth hm) hC
    rw [he,canonical_dual,canonical_angle]
    exact ⟨((m:ℝ)+1)/s,div_pos (by positivity) hs,rfl⟩
  · rintro ⟨s,hs,rfl⟩
    have h : 0 < s := hs
    have hn : 0 < (m:ℝ)+1 := by positivity
    have r := div_pos hn h
    refine ⟨canonical m _ r,(canonical_regular m r).simplicial,?_⟩
    rw [canonical_dual,canonical_angle,div_div_cancel₀ hn.ne']

/-- Theorem 8 for every prescribed dual solid angle in the entire
    open interval. The optimum concerns only the primal solid angle. -/
theorem fixed_dual_maximum (hm : 0 < m) {p : ℝ} (hp : 0 < p) (hp' : p < 1/2) :
    ∃ R : Cone m, RegularSimplex R ∧ angle (dual R) = p ∧
      ∀ C : Cone m, Simplicial C → angle (dual C) = p →
        angle C ≤ angle R ∧ (angle C = angle R ↔ Congruent C R) :=
  BallSection.spherical hm p ((dual_range hm p).mpr ⟨hp,hp'⟩)

end PachSelection.PolarComparison
