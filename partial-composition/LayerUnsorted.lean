module

public import LayerRewire
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted.Ordering
open scoped Classical
variable {n : ℕ} {J : Fin n → Type} [∀ i, Fintype (J i)]

/-- In Theorem 1′ only the numerical formula needs sorted weights.
    The actual block alphabets, promises, opposite-layer degree, and
    weighted outer optimum all retain their given indices. -/
theorem unsorted {f : Promise (Cube (Fin n))} (layer : Layered f)
    (g : ∀ i, Promise (Cube (J i))) (both : ∀ i, Unbounded.Nonconstant (g i)) :
    let w := fun i => bdeg (g i)
    let B := formula f (fun i => w (Tuple.sortDesc w i))
    B ≤ lowerPrice * pairDegree f g ∧
    pairDegree f g ≤ degree (blocks J) (composition f g) ∧
    degree (blocks J) (composition f g) ≤ degree (blocks J) (wildcard f g) ∧
    (degree (blocks J) (wildcard f g) : ℝ) ≤ upperPrice * B ∧
    ∃ d, IsLeast (outerApprox w f) d ∧ B ≤ lowerPrice * d ∧ (d : ℝ) ≤ upperPrice * B := by
  intro w B
  let e := Tuple.sortDesc w
  have result := weighted_composition (J:=domains e J) layer (inputs e g)
    (fun i => both (e i)) (Tuple.antitone_sortDesc w)
  obtain ⟨lo,_,_,hi,d,hd,dl,du⟩ := result
  rw [same_pairs] at lo
  rw [congruent e (forced e g layer)] at hi
  have least : IsLeast (outerApprox (fun i => w (e i)) f) d := hd
  rw [outer_equal e layer w] at least
  exact ⟨lo,pairDegree_le _ _,degree_mono _ (composition_le_wildcard _ _),hi,d,least,dl,du⟩

end PartialComposition.Weighted.Ordering
