module

public import BudgetPins

@[expose] public section
namespace Multi.Hard.Path
open Multi.BudgetPins Multi.QueryTail Multi.ParityEdges

variable {b p : ℕ}

/-- Queries themselves are listed, not the (possibly exponential) tree.
    Prefixes here are chronological, and stop beyond a leaf. -/
def node : {p : ℕ} → QueryTree b p → List Bool → Option (Query b)
  | _, .leaf _, _ => none
  | _, .branch q _, [] => some q
  | _, .branch _ next, h :: t => node (next h) t

/-- The machine stores answers in reverse order so the next answer can
    always be prepended. Missing rows and finished paths return no query. -/
def lookup (ts : List (QueryTree b p)) (i : ℕ) (history : List Bool) :=
  ts[i]?.bind fun t => node t history.reverse

abbrev State (b : ℕ) := Pins b × List Bool

def advance (s : State b) : Option (Query b) → State b
  | none => s
  | some q => let a := forceQuery s.1 q; (a.1,a.2 :: s.2)

def walk (next : List Bool → Option (Query b)) (s : State b) : ℕ → State b
  | 0 => s
  | t+1 => let a := walk next s t; advance a (next a.2)

theorem walk_length (next : List Bool → Option (Query b)) (s : State b) (t : ℕ) :
    (walk next s t).2.length ≤ s.2.length + t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [walk]
    cases next (walk next s t).2 with
    | none => exact ih.trans (Nat.le_succ _)
    | some _ => exact Nat.succ_le_succ ih

private theorem walk_cons (next : List Bool → Option (Query b)) (s : State b) (t : ℕ) :
    walk next s (t+1) = walk next (advance s (next s.2)) t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (fun a : State b => advance a (next a.2)) ih

private theorem walk_idle (next : List Bool → Option (Query b)) (s : State b) (t : ℕ)
    (stop : next s.2 = none) : walk next s t = s := by
  induction t with
  | zero => rfl
  | succ t ih => rw [walk,ih,stop,advance]

/-- Once a leaf is reached, any remaining iterations are idle. The depth
    parameter p is used only in this proof, not as an algorithm input. -/
theorem walk_pins (tree : QueryTree b p) (next : List Bool → Option (Query b)) (s : State b)
    (fuel : ℕ) (room : p ≤ fuel)
    (path : ∀ more, next (more ++ s.2) = node tree more.reverse) :
    (walk next s fuel).1 = (forceTree s.1 tree).1 := by
  induction tree generalizing s fuel with
  | leaf v =>
    rw [walk_idle next s fuel (path [])]
    rfl
  | @branch k q kids ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have atRoot : next s.2 = some q := path []
      rw [walk_cons,atRoot]
      refine ih (forceQuery s.1 q).2 (advance s (some q)) fuel (by omega) ?_
      intro more
      change next (more ++ ((forceQuery s.1 q).2 :: s.2)) = _
      rw [← List.singleton_append,← List.append_assoc,path,List.reverse_append]
      rfl

def runRow (ts : List (QueryTree b p)) (i : ℕ) (a : Pins b) : Pins b :=
  (walk (lookup ts i) (a,[]) b).1

def runRows (ts : List (QueryTree b p)) (a : Pins b) : ℕ → Pins b
  | 0 => a
  | i+1 => runRow ts i (runRows ts a i)

private theorem remaining (ts : List (QueryTree b p)) (a : Pins b) (i : ℕ) (bound : p ≤ b) :
    (forceBudget (runRows ts a i) (ts.drop i)).1 = (forceBudget a ts).1 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [← ih,runRows]
    by_cases hi : i < ts.length
    · have pins : runRow ts i (runRows ts a i) = (forceTree (runRows ts a i) ts[i]).1 := by
        apply walk_pins _ _ _ _ bound
        intro more
        simp [lookup,hi]
      rw [pins,List.drop_eq_getElem_cons hi,forceBudget]
    · have idle : runRow ts i (runRows ts a i) = runRows ts a i := by
        unfold runRow
        rw [walk_idle _ _ _ (by simp [lookup,List.getElem?_eq_none (le_of_not_gt hi)])]
      rw [idle,List.drop_eq_nil_of_le (le_of_not_gt hi),List.drop_eq_nil_of_le (by omega : ts.length ≤ i+1)]

theorem runRows_eq (ts : List (QueryTree b p)) (bound : p ≤ b) (len : ts.length ≤ b) :
    runRows ts (blank b) b = (forceBudget (blank b) ts).1 := by
  have h := remaining ts (blank b) b bound
  rw [List.drop_eq_nil_of_le len,forceBudget] at h
  exact h

end Multi.Hard.Path
