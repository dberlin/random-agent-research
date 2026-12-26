module

public import QueryTail

@[expose] public section
namespace Multi.BudgetPins
open Multi.ParityEdges Multi.QueryTail Finset

variable {b p : ℕ}

/-- The values off `fixed` just give a default completion. -/
structure Pins (b : ℕ) where
  fixed : Finset (Fin b)
  word : Cube b

def Respects (a : Pins b) (x : Cube b) : Prop := ∀ i ∈ a.fixed, x i = a.word i

/-- Skip known false literals. The first free literal can be made true;
there is no need to learn the values of the remaining literals. -/
def forceQuery (a : Pins b) : Query b → Pins b × Bool
  | .stop v => (a, v)
  | .lit i v q =>
    if i ∈ a.fixed then
      if a.word i = v then (a, true) else forceQuery a q
    else (⟨insert i a.fixed, fun j => if j = i then v else a.word j⟩, true)

theorem query_spec (a : Pins b) (q : Query b) :
    let r := forceQuery a q
    r.1.fixed.card ≤ a.fixed.card + 1 ∧
    ∀ x, Respects r.1 x → Respects a x ∧ evalQuery q x = r.2 := by
  induction q with
  | stop v => exact ⟨Nat.le_succ _, fun _ h => ⟨h, rfl⟩⟩
  | lit i v q ih =>
    by_cases h : i ∈ a.fixed
    · by_cases e : a.word i = v
      · simp only [forceQuery, ite_eq_left h, ite_eq_left e]
        refine ⟨Nat.le_succ _, fun x hx => ⟨hx, ?_⟩⟩
        simp [evalQuery, hx i h, e]
      · simp only [forceQuery, ite_eq_left h, ite_eq_right e]
        refine ⟨ih.1, fun x hx => ?_⟩
        obtain ⟨ha, hv⟩ := ih.2 x hx
        exact ⟨ha, by simp [evalQuery, ha i h, e, hv]⟩
    · simp only [forceQuery, ite_eq_right h]
      refine ⟨(card_insert_of_notMem h).le, fun x hx => ⟨?_, ?_⟩⟩
      · intro j hj
        have ne : j ≠ i := fun eq => h (eq ▸ hj)
        simpa [ne] using hx j (mem_insert_of_mem hj)
      · have hv : x i = v := by simpa using hx i (mem_insert_self _ _)
        simp [evalQuery, hv]

/-- Follow only the chosen branch, even for a very large implicit tree. -/
def forceTree (a : Pins b) : {p : ℕ} → QueryTree b p → Pins b × Bool
  | _, .leaf v => (a, v)
  | _, .branch q next =>
    let r := forceQuery a q
    forceTree r.1 (next r.2)

theorem tree_spec (a : Pins b) (t : QueryTree b p) :
    let r := forceTree a t
    r.1.fixed.card ≤ a.fixed.card + p ∧
    ∀ x, Respects r.1 x → Respects a x ∧ evalTree t x = r.2 := by
  induction t generalizing a with
  | leaf v => exact ⟨le_rfl, fun _ h => ⟨h, rfl⟩⟩
  | @branch depth q next ih =>
    have first := query_spec a q
    have tail := ih (forceQuery a q).2 (forceQuery a q).1
    simp only [forceTree]
    refine ⟨tail.1.trans ?_, fun x hx => ?_⟩
    · exact (Nat.add_le_add_right first.1 depth).trans (by omega)
    · obtain ⟨hm, ht⟩ := tail.2 x hx
      obtain ⟨ha, hq⟩ := first.2 x hm
      exact ⟨ha, by rw [evalTree, hq]; exact ht⟩

def forceBudget (a : Pins b) : List (QueryTree b p) → Pins b × List Bool
  | [] => (a, [])
  | t :: ts =>
    let r := forceTree a t
    let tail := forceBudget r.1 ts
    (tail.1, r.2 :: tail.2)

theorem budget_spec (a : Pins b) (ts : List (QueryTree b p)) :
    let r := forceBudget a ts
    r.1.fixed.card ≤ a.fixed.card + p * ts.length ∧
    ∀ x, Respects r.1 x → Respects a x ∧ output (ts.map compileTree) x = r.2 := by
  induction ts generalizing a with
  | nil => exact ⟨by simp [forceBudget], fun _ h => ⟨h, rfl⟩⟩
  | cons t ts ih =>
    have first := tree_spec a t
    have tail := ih (forceTree a t).1
    simp only [forceBudget, List.length_cons, Nat.mul_succ]
    refine ⟨tail.1.trans ?_, fun x hx => ?_⟩
    · exact (Nat.add_le_add_right first.1 (p * ts.length)).trans (by omega)
    · obtain ⟨hm, ht⟩ := tail.2 x hx
      obtain ⟨ha, hv⟩ := first.2 x hm
      rw [output_compileTree] at ht
      exact ⟨ha, by rw [output_compileTree, List.map_cons, hv, ht]⟩

def blank (b : ℕ) : Pins b := ⟨∅, fun _ => false⟩

/-- The common-budget subcube contains an edge of opposite parities whenever
`p * v < b`. The edge can be taken at *any* coordinate outside the pins. -/
theorem common_budget_edge (ts : List (QueryTree b p)) (room : p * ts.length < b) :
    let r := forceBudget (blank b) ts
    r.1.fixed.card ≤ p * ts.length ∧
    (∀ x, Respects r.1 x → output (ts.map compileTree) x = r.2) ∧
    (∃ i, i ∉ r.1.fixed) ∧
    ∀ i, i ∉ r.1.fixed → ∀ x, Respects r.1 x →
      parity (flip i x) = !parity x ∧ output (ts.map compileTree) (flip i x) = r.2 := by
  let r := forceBudget (blank b) ts
  have spec := budget_spec (blank b) ts
  have cost : r.1.fixed.card ≤ p * ts.length := by simpa [r, blank] using spec.1
  refine ⟨cost, fun x h => (spec.2 x h).2, ?_, ?_⟩
  · by_contra! h
    have full : r.1.fixed = univ := eq_univ_of_forall h
    rw [full, card_univ, Fintype.card_fin] at cost
    exact (Nat.not_le_of_gt room) cost
  · intro i hi x hx
    refine ⟨parity_flip i x, (spec.2 _ ?_).2⟩
    intro j hj
    have ne : j ≠ i := fun eq => hi (eq ▸ hj)
    simpa [ParityEdges.flip, ne] using hx j hj

#check common_budget_edge
#print axioms query_spec
#print axioms tree_spec
#print axioms budget_spec
#print axioms common_budget_edge
end Multi.BudgetPins
