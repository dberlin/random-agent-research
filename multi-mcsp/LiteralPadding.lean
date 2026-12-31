module

public import LiteralThreshold

@[expose] public section
namespace Multi.Hard.Literals
open Multi.BudgetPins Multi.QueryTail Multi.ParityEdges

variable {b p q : ℕ}

/-- Padding by empty ORs is useful for counting only. Both the output bit
    and the entire state update of the forcing algorithm are preserved. -/
theorem pad_query (t : QueryTree b q) (le : q ≤ p) :
    ∃ r : QueryTree b p, (∀ x, evalTree r x = evalTree t x) ∧
      ∀ a, forceTree a r = forceTree a t := by
  induction p,le using Nat.le_induction with
  | base => exact ⟨t,fun _ => rfl,fun _ => rfl⟩
  | succ p _ ih =>
    obtain ⟨r,ok,cost⟩ := ih
    exact ⟨.branch (.stop false) (fun _ => r),ok,cost⟩

theorem pad_queries (ts : List (QueryTree b q)) (le : q ≤ p) :
    ∃ rs : List (QueryTree b p), rs.length = ts.length ∧
      (∀ x, output (rs.map compileTree) x = output (ts.map compileTree) x) ∧
      ∀ a, forceBudget a rs = forceBudget a ts := by
  induction ts with
  | nil => exact ⟨[],rfl,fun _ => rfl,fun _ => rfl⟩
  | cons t ts ih =>
    obtain ⟨r,ok,one⟩ := pad_query t le
    obtain ⟨rs,len,rest,updates⟩ := ih
    refine ⟨r :: rs,by simp [len],fun x => ?_,fun a => ?_⟩
    · rw [output_compileTree,output_compileTree,List.map_cons,List.map_cons,ok]
      have tail := rest x
      rw [output_compileTree,output_compileTree] at tail
      rw [tail]
    · simp only [forceBudget,one,updates]

end Multi.Hard.Literals
