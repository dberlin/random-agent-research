module

public import NumericWinner
public import LiteralRows

@[expose] public section
noncomputable section
namespace Multi.Hard.Numeric
open Filter Multi.ParityEdges Multi.QueryTail Multi.Hard.LogRows
open scoped Classical

lemma pad_rank {k : ℕ} (w : List Bool) (small : w.length ≤ k) :
    rank (List.ofFn fun i : Fin k => w[i.val]?.getD false) = rank w := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [test_rank,test_rank]
  by_cases h : i < k
  · rw [List.getElem?_eq_getElem (by simpa using h),List.getElem_ofFn]
    rfl
  · rw [List.getElem?_eq_none (by simpa using le_of_not_gt h),
        List.getElem?_eq_none (small.trans (le_of_not_gt h))]

variable (g : List Bool → List Bool) (K : ℕ)

def width (K j : ℕ) := K*(j+3)

/-- A local semantic property of each individual bit; no uniform access
    to its witnessing query tree, to a path, or to the literals is given. -/
def BudgetQueries (j : ℕ) := ∀ i : Fin (width K j),
  Literal.Computes (dyadic j).b (width K j) (fun x => (g (adjacency j x))[i.val]?.getD false)

lemma recover (j : ℕ) (len : Short g K j) (tests : BudgetQueries g K j) :
    ∃ l : List (QueryTree (dyadic j).b (width K j)), l.length = width K j ∧
      ∀ x, rank (output (l.map compileTree) x) = rank (g (adjacency j x)) := by
  choose t h using fun i => (tests i).tree
  refine ⟨List.ofFn t,by simp,fun x => ?_⟩
  rw [output_compileTree, List.map_ofFn]
  refine Eq.trans ?_ (pad_rank _ (len x))
  exact congrArg rank (congrArg List.ofFn (funext fun i => h i x))

/-- These witnesses are used only to transfer a counting obstruction to
    the printed scores. The executable choice is `chooseOdd g K`. -/
lemma witness (bits : ∀ᶠ j in atTop, Short g K j ∧ BudgetQueries g K j) :
    ∃ bs : BudgetForest (width K), ∀ᶠ j in atTop, (bs j).length = width K j ∧
      (∀ x, price bs j x = rank (g (adjacency j x))) ∧ winner bs K j = chooseOdd g K j := by
  let valid := fun j => Short g K j ∧ BudgetQueries g K j
  let bs : BudgetForest (width K) := fun j => if v : valid j then (recover g K j v.1 v.2).choose else []
  refine ⟨bs,?_⟩
  filter_upwards [bits] with j h
  have spec : (bs j).length = width K j ∧ ∀ x, price bs j x = rank (g (adjacency j x)) := by
    unfold price budgetBits
    dsimp only [bs]
    rw [dite_eq_left h]
    exact (recover g K j h.1 h.2).choose_spec
  refine ⟨spec.1,spec.2,?_⟩
  have eq : LogRows.score bs K j = score g K j := by
    funext seed
    simp only [LogRows.score,score,spec.2]
  rw [winner,chooseOdd,eq]

end Multi.Hard.Numeric
