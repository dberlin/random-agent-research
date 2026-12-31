module

public import LadderFraction

@[expose] public section
namespace Multi.Literal
open Multi.ParityEdges Multi.QueryTail

/-- Literal lists are not sets: repetitions, complementary literals and
    constants at any position are permitted. The empty OR is false. -/
abbrev Test (b : ℕ) := List (Bool ⊕ (Fin b × Bool))

variable {b p : ℕ}

def holds (x : Cube b) : Bool ⊕ (Fin b × Bool) → Bool
  | .inl c => c
  | .inr (i,c) => x i == c

def normalize : Test b → Query b
  | [] => .stop false
  | .inl true :: _ => .stop true
  | .inl false :: ts => normalize ts
  | .inr (i,c) :: ts => .lit i c (normalize ts)

theorem normalize_eval (x : Cube b) (ts : Test b) :
    evalQuery (normalize ts) x = ts.any (holds x) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rcases t with (_|_)|⟨i,c⟩ <;> simp [normalize,evalQuery,holds,ih]

/-- At most p adaptive queries. Early termination is allowed separately
    on every branch, including at the root. -/
inductive Computes (b : ℕ) : ℕ → (Cube b → Bool) → Prop where
  | leaf {d} (v : Bool) : Computes b d (fun _ => v)
  | ask {d} (t : Test b) {f : Bool → Cube b → Bool} (children : ∀ a, Computes b d (f a)) :
      Computes b (d+1) (fun x => f (t.any (holds x)) x)

/-- Exact depth padding needs only constant false queries. This is a
    counting witness, not a tree supplied to a uniform table printer. -/
theorem Computes.tree {f : Cube b → Bool} (h : Computes b p f) :
    ∃ t : QueryTree b p, ∀ x, evalTree t x = f x := by
  induction h with
  | @leaf d v =>
    induction d with
    | zero => exact ⟨.leaf v,fun _ => rfl⟩
    | succ d ih =>
      obtain ⟨t,ok⟩ := ih
      exact ⟨.branch (.stop false) (fun _ => t),ok⟩
  | ask q _ ih =>
    choose t eq using ih
    refine ⟨.branch (normalize q) t,fun x => ?_⟩
    rw [evalTree,normalize_eval,eq]

/-- A switch restriction may identify coordinates, complement them, or
    substitute constants. The ordered query list is retained. -/
def substitute {m : ℕ} (σ : Fin b → Bool ⊕ (Fin m × Bool)) :
    Bool ⊕ (Fin b × Bool) → Bool ⊕ (Fin m × Bool)
  | .inl c => .inl c
  | .inr (i,c) => match σ i with
    | .inl v => .inl (v == c)
    | .inr (j,a) => .inr (j,a == c)

theorem restrict_test {m : ℕ} (σ : Fin b → Bool ⊕ (Fin m × Bool)) (x : Cube m) (ts : Test b) :
    (ts.map (substitute σ)).any (holds x) = ts.any (holds (fun i => holds x (σ i))) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have lit : holds x (substitute σ t) = holds (fun i => holds x (σ i)) t := by
      rcases t with c|⟨i,c⟩
      · rfl
      · cases e : σ i with
        | inl v => simp [substitute,holds,e]
        | inr v =>
          obtain ⟨j,a⟩ := v
          cases c <;> cases a <;> cases h : x j <;> simp [substitute,holds,e,h]
    rw [List.map_cons,List.any_cons,List.any_cons,lit,ih]

theorem Computes.restrict {m : ℕ} {f : Cube b → Bool} (h : Computes b p f)
    (σ : Fin b → Bool ⊕ (Fin m × Bool)) : Computes m p (fun x => f (fun i => holds x (σ i))) := by
  induction h with
  | leaf v => exact .leaf v
  | ask q _ ih =>
    have ans := Computes.ask (q.map (substitute σ)) ih
    simpa only [restrict_test] using ans

end Multi.Literal
