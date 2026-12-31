module

public import LiftConjunctions

@[expose] public section
noncomputable section
namespace PartialComposition.Iterated
open Pattern Finset
open scoped Classical
variable {I T J : Type} [Fintype T] [Fintype J]

/-- A list only needs to be unambiguous on legal inputs. This distinction
    is essential when certificates do not visit an entire subtree. -/
def Listed (f : Promise (Cube I)) (m w : ℕ) :=
  ∃ (T J : Type) (_ : Fintype T) (_ : Fintype J) (k : T → J → I) (v : T → J → Bool) (c : T → Bool),
    Fintype.card T ≤ m ∧ Fintype.card J = w ∧ UniqueTerms f k v c

def signed (k : T → J → I) (v : T → J → Bool) (c : T → Bool) (x : Cube I) :=
  ∑ t, sgn (c t) * ∏ j, if x (k t j) = v t j then (1:ℝ) else 0

theorem signed_exact {f : Promise (Cube I)} {k : T → J → I} {v : T → J → Bool} {c : T → Bool}
    (h : UniqueTerms f k v c) : Deg (ordinary I).coord (Fintype.card J) (signed k v c) ∧
      ∀ x b, f x = some b → signed k v c x = sgn b := by
  constructor
  · unfold signed
    refine Deg.sum (univ : Finset T)
      (fun t (x : Cube I) => sgn (c t) * ∏ j, if x (k t j) = v t j then (1:ℝ) else 0) ?_
    intro t _
    apply Deg.smul
    rw [← card_univ]
    refine Deg.prod (univ : Finset J)
      (fun j (x : Cube I) => if x (k t j) = v t j then (1:ℝ) else 0) fun j _ => ?_
    convert ((Deg.constant 1).add ((Deg.var (x:=(ordinary I).coord) (k t j)).smul (sgn (v t j)))).div 2 using 1
    funext x
    change _ = (1 + sgn (v t j) * sgn (x (k t j))) / 2
    cases v t j <;> cases x (k t j) <;> norm_num [sgn]
  intro x b e
  obtain ⟨t,hit,col,u⟩ := h x b e
  rw [signed,sum_eq_single_of_mem t (mem_univ _)]
  · simp [hit,col]
  intro s _ ne
  obtain ⟨j,bad⟩ := not_forall.mp (mt (u s) ne)
  rw [prod_eq_zero (mem_univ j) (ite_eq_right bad),mul_zero]

end PartialComposition.Iterated
