module

public import ErasureActivation

@[expose] public section
namespace LeakyCovers.ErasureActivation
open BinaryRow (same)
open BinaryRadix BinaryVisitCost VisitStorage IncrementCost RowRouter ErasureSource
open ErasureAddress

/-! The structural loop lengths are unrolling bounds. They are never used
as addresses. The row and site cursors advance forward; the column cursor
runs forward on descent, so the reads on return run high degree first. -/

variable {A W d k L Q : ℕ} {bs xs : List Bool} {hq : Q ≤ 2^d}

section Stream
variable {α : Type} (emit : Bool → α → Reg → α)

def eval (A : ℕ) (c : Config) (row xs bs x : List Bool) :
    ℕ → List Bool → List Bool → Bool → α → (List Bool × α) × ℕ
  | 0, col, _, go, s => readBits (emit go) xs c.size c.cols row col s
  | n+1, col, rem, go, s =>
    let h := advance A go col rem
    let t := eval A c row xs bs x n h.next h.left h.active s
    let p := multiply (emit h.active) bs t.1.1 x (emit h.active t.1.2 .muls)
    let a := readBits (emit h.active) xs c.size c.cols row col p.2
    (xorRun (emit h.active) p.1 a.1.1 (emit h.active a.1.2 .adds), t.2+a.2+h.cost)

private theorem columns (c : Config) (row xs bs x : List Bool) (n start : ℕ)
    (js : Fin (n+1) → Fin (k+1)) (order : ∀ j, (js j).val = start+j.val)
    (fit : k+1 < 2^A) (s : α) :
    eval emit A c row xs bs x n (word A start) (word A (n+1)) true s =
      let v := evalBits (emit true) c.size c.cols row xs bs x n
        (fun j => word A (js j).val) s
      (v.1, v.2 + stepCost A*n) := by
  have first : (js 0).val = start := order 0
  induction n generalizing start with
  | zero => simp only [eval, evalBits, first, Nat.mul_zero, Nat.add_zero]
  | succ n ih =>
    have last := (js (Fin.last (n+1))).isLt
    rw [order, Fin.val_last] at last
    have e : ∀ j : Fin (n+1), (js j.succ).val = start+1+j.val := by
      intro j
      rw [order, Fin.val_succ]; omega
    have recEq := ih (start+1) (fun j => js j.succ) e (e 0)
    simp only [eval, advance_spec (show start+1 < 2^A by omega)
      (show n+1+1 < 2^A by omega), recEq, evalBits, first, Nat.mul_succ]
    rw [Nat.add_right_comm _ (stepCost A*n), Nat.add_assoc _ (stepCost A*n)]

/-- The only word inputs for the evaluation are the shared parameters,
the current row cursor and the actual tape, modulus and field node. -/
theorem eval_live {x : List Bool} {i : Fin L} {v a b} (r : Room A d k Q L)
    (e : Eval (h := k) d xs bs x i k id v a b) (s : α) :
    eval emit A (config A d k Q L) (word A i.val) xs bs x k (word A 0) (word A (k+1)) true s =
      (evaluate (k := k) (emit true) d xs bs x i k id s, fee A b + stepCost A*k) := by
  rw [columns emit _ _ _ _ _ k 0 (id : Fin (k+1) → Fin (k+1))
    (fun j => (Nat.zero_add j.val).symm) r.cols]
  simp only [config, ErasureAddress.eval_spec (emit true) r.width e]

def visitNodes (A d k : ℕ) (c : Config) (row bs xs : List Bool) :
    ℕ → List Bool → List Bool → Bool → List (List Bool) → α → (Bool × α) × ℕ
  | 0, _, _, _, _, s => ((true,s),0)
  | n+1, idx, rem, go, seen, s =>
    let j := advance A go idx rem
    let v := eval emit A c row xs bs (node d idx) k (word A 0) c.cols j.active
      (emit j.active s .evaluations)
    let t := probeRun (emit j.active) v.1.1 seen v.1.2
    if t.1 then
      let u := visitNodes A d k c row bs xs n j.next j.left t.1 (v.1.1 :: seen) t.2
      (u.1, u.2 + (v.2+j.cost))
    else ((false,t.2), v.2+j.cost)

private theorem cmp (us vs : List Bool) (s : α) :
    (compareRun (emit true) us vs s).1 = (same us vs).1 := by
  induction us generalizing vs s with
  | nil => cases vs <;> rfl
  | cons b us ih =>
    cases vs with
    | nil => rfl
    | cons c vs => simp only [compareRun, same]; split <;> simp [ih]

private theorem probe {x ys ok n} (p : Probe x ys ok n) (s : α) :
    (probeRun (emit true) x ys s).1 = ok := by
  induction p generalizing s with
  | nil => rfl
  | hit h => simp only [probeRun, cmp, h, ite_true]
  | miss h _ ih => simp only [probeRun, cmp, ite_eq_right h, ih]

private theorem eval_val {x : List Bool} {i : Fin L} {v a b}
    (e : Eval (h := k) d xs bs x i k id v a b) (s : α) :
    (evaluate (k := k) (emit true) d xs bs x i k id s).1 = v.1 := by
  rw [source_eval, e.value_eq]

def nodeCost (A k : ℕ) := stepCost A*k + stepCost A

/-- A stopped scan pays for the entire colliding evaluation but no later
node. The equality holds for arbitrary sinks, hence also for trace sinks. -/
theorem nodes_live {i : Fin L} {js seen t b} (r : Room A d k Q L) (size : d ≤ A)
    (c : Scan d k bs (nodes hq) xs i js seen t b) (start : ℕ)
    (order : Consecutive start js) (len : js.length ≤ Q) (s : α) :
    visitNodes emit A d k (config A d k Q L) (word A i.val) bs xs js.length
      (word A start) (word A js.length) true seen s =
      (scanRun (emit true) d k bs (nodes hq) xs i js seen s,
        fee A b + nodeCost A k*t.evaluations) := by
  induction c generalizing start s with
  | nil => simp [visitNodes, scanRun, fee, Reads.zero]
  | @stop j js seen v a u n e p =>
    have high : start+1 < 2^A := by rw [← order.head]; exact Nat.lt_of_le_of_lt j.isLt r.nodes
    have rem : js.length+1 < 2^A := len.trans_lt r.nodes
    have site : node d (word A start) = nodes hq j := order.head ▸ node_spec size hq j
    have col : (config A d k Q L).cols = word A (k+1) := rfl
    simp only [List.length_cons, visitNodes, advance_spec high rem, site, col,
      eval_live emit r e, scanRun, eval_val emit e, probe emit p, Bool.false_eq_true,
      ite_false, nodeCost, Nat.mul_one, Nat.add_assoc]
  | @next j js seen v a u n t b e p _ ih =>
    have high : start+1 < 2^A := by rw [← order.head]; exact Nat.lt_of_le_of_lt j.isLt r.nodes
    have rem : js.length+1 < 2^A := len.trans_lt r.nodes
    have site : node d (word A start) = nodes hq j := order.head ▸ node_spec size hq j
    have col : (config A d k Q L).cols = word A (k+1) := rfl
    have tail : js.length ≤ Q := (Nat.le_succ _).trans len
    simp only [List.length_cons, visitNodes, advance_spec high rem, site, col,
      eval_live emit r e, scanRun, eval_val emit e, probe emit p, ite_true,
      ih _ order.tail tail, Nat.mul_succ]
    congr 1
    simp only [fee, Reads.add, nodeCost]
    ring

def single (A d k Q : ℕ) (c : Config) (bs xs row : List Bool) (go : Bool) (s : α) :=
  let t := emit go s .rows
  if c.check then visitNodes emit A d k c row bs xs Q (word A 0) c.nodes c.check [] t
  else ((true,t),0)

theorem row_live {i : Fin L} {t b} (r : Room A d k Q L) (size : d ≤ A)
    (c : Check d k bs (nodes hq) xs i t b) (s : α) :
    single emit A d k Q (config A d k Q L) bs xs (word A i.val) true s =
      (rowRun (emit true) d k bs (nodes hq) xs i s, fee A b + nodeCost A k*t.evaluations) := by
  unfold Check at c
  unfold single rowRun
  by_cases h : Q ≤ 1
  · rw [ite_eq_left h] at c
    simp [config, h, c.1, c.2, fee, Reads.zero]
  · rw [ite_eq_right h] at c
    have eq := nodes_live emit r size c 0 (consecutive_range Q) (List.length_finRange.le)
      (emit true s .rows)
    simpa only [config, List.length_finRange, h, not_false_eq_true, decide_true, ite_true,
      ite_false] using eq

/-- Actual one-hot activations for every filtering request in order,
including the first row pulse and any terminating collision. -/
theorem row_stream (sink : α → Lines → α) {i : Fin L} {t b}
    (r : Room A d k Q L) (size : d ≤ A) (c : Check d k bs (nodes hq) xs i t b) (s : α) :
    let es := rowEvents d k bs (nodes hq) xs i
    single (edge sink) A d k Q (config A d k Q L) bs xs (word A i.val) true (s,true,0) =
      (((test d k bs (nodes hq) xs i).1,
        es.foldl (fun a j => sink a (request j)) s, true, 23*es.length),
        fee A b + nodeCost A k*t.evaluations) := by
  simp only [row_live _ r size c, source_row, edge_stream, Nat.zero_add]

end Stream

#check row_stream
#print axioms row_stream

end LeakyCovers.ErasureActivation
