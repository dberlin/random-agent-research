module

public import ResidualDegree
public import ResidualLayers
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted.Residual
open scoped Classical
variable {n : ℕ} {J : Fin n → Type} [∀ i, Fintype (J i)]

/-- Sort only the nonconstant blocks, retaining their original domains. -/
def order (g : ∀ i, Promise (Cube (J i))) : Fin (Fintype.card (Active g)) ≃ Active g :=
  let e := (Fintype.equivFin (Active g)).symm
  (Tuple.sortDesc (fun j => bdeg (inner e j))).trans e

lemma sorted (g : ∀ i, Promise (Cube (J i))) : Antitone (fun j => bdeg (inner (order g) j)) :=
  Tuple.antitone_sortDesc (fun j => bdeg (inner (Fintype.equivFin (Active g)).symm j))

/-- Theorem 1′ including the degenerate block paragraph. Ordinary degree
    vanishes if even one block has empty promise; otherwise the same
    two-layer lower bound controls both original degrees. For wildcards
    both bounds use the residual layers even in the empty-block case. -/
theorem all_blocks {f : Promise (Cube (Fin n))} (layer : Layered f)
    (g : ∀ i, Promise (Cube (J i))) :
    let e := order g
    let F := outer e f
    let G := inner e
    let w := fun j => bdeg (G j)
    Layered F ∧ Antitone w ∧
    formula F w ≤ lowerPrice * pairDegree F G ∧
    pairDegree F G ≤ degree (blocks J) (wildcard f g) ∧
    (degree (blocks J) (wildcard f g) : ℝ) ≤ upperPrice * formula F w ∧
    (if ∀ i, inhabitedAt (g i) then
      pairDegree F G ≤ degree (blocks J) (composition f g) ∧
        degree (blocks J) (composition f g) ≤ degree (blocks J) (wildcard f g)
      else degree (blocks J) (composition f g) = 0) ∧
    ∃ d, IsLeast (outerApprox w F) d ∧ formula F w ≤ lowerPrice * d ∧
      (d : ℝ) ≤ upperPrice * formula F w := by
  intro e F G w
  have hl : Layered F := layered e layer
  have ho : Antitone w := sorted g
  obtain ⟨lo,mid,cmp,hi,opt⟩ := weighted_composition hl G (fun j => (e j).property) ho
  obtain ⟨wild,ord⟩ := degree_reduction e f
  rw [wild,ord]
  refine ⟨hl,ho,lo,mid.trans cmp,hi,?_,opt⟩
  by_cases full : ∀ i, inhabitedAt (g i)
  · simp only [ite_eq_left full]
    exact ⟨mid,cmp⟩
  · simp only [ite_eq_right full]

end PartialComposition.Weighted.Residual
