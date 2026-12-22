import Mathlib
import Hypercube

/-!
# A subgraph of minimum degree six with 96 vertices (Theorem 34)

In `Q 7` the vertices whose coordinates `5` and `6` are not both `true` form `Q 5` times a path
with three vertices. `order96_card`: there are 96 of them; `order96_degree`: every one of them has
at least six of its seven neighbours `flp x i` among them.
-/

namespace InducedMatchingCovers

open Finset

/-- The vertices of `Q 7` whose coordinates `5` and `6` are not both `true`. -/
def InS96 (x : Cube 7) : Prop := ¬(x 5 = true ∧ x 6 = true)

instance : DecidablePred InS96 := fun x => by unfold InS96; infer_instance

theorem order96_card : (univ.filter InS96).card = 96 := by decide

theorem order96_degree (x : Cube 7) (hx : InS96 x) :
    6 ≤ (univ.filter fun i : Fin 7 => InS96 (flp x i)).card := by
  have h : ∀ a b c d e f g : Bool, InS96 ![a, b, c, d, e, f, g] →
      6 ≤ (univ.filter fun i : Fin 7 => InS96 (flp ![a, b, c, d, e, f, g] i)).card := by
    decide
  have hx' : x = ![x 0, x 1, x 2, x 3, x 4, x 5, x 6] := by
    funext i; fin_cases i <;> rfl
  rw [hx'] at hx ⊢
  exact h _ _ _ _ _ _ _ hx

end InducedMatchingCovers

#print axioms InducedMatchingCovers.order96_card
#print axioms InducedMatchingCovers.order96_degree
