module
public import CircuitPrinter

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.CircuitPrint

/-- Sequential implementation of the only array lookup in a predicate.
    Each crossed record pays for the countdown, moving a full register
    and returning over the same record. The list itself is preserved. -/
def readColumn : List ℕ → ℕ → ℕ × ℕ
  | [], _ => (0,8)
  | x::_, 0 => (x,8)
  | _::xs, j+1 =>
    let r := readColumn xs j
    (r.1,r.2+8)

theorem readColumn_eq (xs : List ℕ) (j : ℕ) (hit : j < xs.length) :
    readColumn xs j = (xs[j],8*(j+1)) := by
  induction xs generalizing j with
  | nil => simp at hit
  | cons x xs ih =>
    cases j with
    | zero => rfl
    | succ j =>
      have e : j < xs.length := Nat.lt_of_succ_lt_succ hit
      rw [readColumn,ih j e,List.getElem_cons_succ,Nat.mul_succ 8 (j+1)]

/-- Ascent in group order. Scan the column even if masked out. The
    non-lookup actions cover selecting a pattern bit, gating, XORing,
    advancing and returning the loop counter, and all register transfers. -/
def accumulate (xs : List ℕ) (x : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | j+1 =>
    let prev := accumulate xs x j
    let col := readColumn xs j
    (prev.1 ^^^ (if x.testBit j then col.1 else 0),prev.2+(32+col.2))

theorem accumulate_eq (xs : List ℕ) (x j : ℕ) (hit : j ≤ xs.length) :
    let r := accumulate xs x j
    r.1 = applyColumns (fun p => xs[p]?.getD 0) j x ∧ r.2 ≤ j*(32+8*(xs.length+1)) := by
  induction j with
  | zero => simp [accumulate,applyColumns]
  | succ j ih =>
    obtain ⟨same,cost⟩ := ih (Nat.le_of_succ_le hit)
    have h : j < xs.length := hit
    simp only [accumulate,readColumn_eq xs j h,applyColumns,List.getElem?_eq_getElem h,
      Option.getD_some,same,true_and]
    rw [Nat.succ_mul j]; omega

/-- Explicitly priced refinement of the last-layer predicate. Even
    repeated walks, as opposed to a shared syndrome cache, are included. -/
def walkEdge (m k : ℕ) (xs : List ℕ) (j x : ℕ) : Bool × ℕ :=
  let r := accumulate xs (x % 2^k) k
  (decide (r.1 % 2^m = j % 2^m),96+r.2)

theorem walkEdge_spec (m k : ℕ) (xs : List ℕ) (j x : ℕ) (size : xs.length = k) :
    (walkEdge m k xs j x).1 = syndromeEdge m k xs j x ∧
      (walkEdge m k xs j x).2 ≤ edgeOps k := by
  obtain ⟨eq,bound⟩ := accumulate_eq xs (x % 2^k) k size.ge
  rw [size] at bound
  exact ⟨by simp only [walkEdge,syndromeEdge,eq],Nat.add_le_add_left bound _⟩

/-- The physical history satisfies the length precondition. In particular
    the sentinel case of readColumn is not a source of column values. -/
theorem walk_history (N j x : ℕ) :
    let p := data N
    (walkEdge p.m p.k p.columns j x).1 = syndromeEdge p.m p.k p.columns j x ∧
      (walkEdge p.m p.k p.columns j x).2 ≤ edgeOps p.k :=
  walkEdge_spec _ _ _ _ _ (column_fit N).1

end PartialComposition.Secret.Linear.Sweep.CircuitPrint
