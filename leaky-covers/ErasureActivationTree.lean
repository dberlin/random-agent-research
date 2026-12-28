module

public import ErasureActivationFilter

@[expose] public section
namespace LeakyCovers.ErasureActivation
open BinaryRow hiding fee
open BinaryRadix BinaryVisitCost VisitStorage IncrementCost RowRouter ErasureSource
open ErasureAddress BinaryRemainder GrowingVisit

variable {A W d k L Q : ℕ} {bs xs : List Bool} {hq : Q ≤ 2^d}

/-- Setup uses the same token and lines as the filter. -/
theorem setup_stream {α : Type} (sink : α → Lines → α) (d : ℕ) (s : α) :
    setup (edge sink true) d (s,true,0) =
      ((findBits d).1, (setupEvents d).foldl (fun a i => sink a (request i)) s,
        true, 23*(setupEvents d).length) := by
  rw [source_setup, edge_stream, Nat.zero_add]

theorem setup_live (small : (findBits d).2 < 2^W) :
    setup (edge (deliver W) true) d (clear W,true,0) =
      ((setup (send W) d (clear W)).1, (setup (send W) d (clear W)).2,
        true, 23*(findBits d).2) := by
  have e := (clock_tally (setupEvents d) (fun _ => word W 0) (fun _ => word_length W 0)).1
  have eq := RowRouter.setup_spec small
  unfold setupClock at eq
  have length := congrArg (fun z : Words × Wire => z.2.cost) (e.symm.trans eq)
  have len := Nat.eq_of_mul_eq_mul_left (by unfold rate; omega : 0 < rate W) length
  rw [setup_stream, source_setup, len]
  rfl

private theorem single_live {i : Fin L} {t b} (r : Room A d k Q L) (size : d ≤ A)
    (c : Check d k bs (nodes hq) xs i t b)
    (fit : Fits W (rowDelta (test d k bs (nodes hq) xs i).2 t b)) :
    let inc := rowDelta (test d k bs (nodes hq) xs i).2 t b
    let old := rowRun (send W) d k bs (nodes hq) xs i (clear W)
    single (edge (deliver W)) A d k Q (config A d k Q L) bs xs (word A i.val) true
      (clear W,true,0) = ((old.1,old.2,true,23*mass inc), fee A b + nodeCost A k*t.evaluations) := by
  have e := (clock_tally (rowEvents d k bs (nodes hq) xs i) (fun _ => word W 0)
    (fun _ => word_length W 0)).2
  rw [IncrementCost.row_spec c fit] at e
  have len := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 5*W+1) e.symm
  simp only [row_stream _ r size c, source_row, len]
  rfl

/-- No row numbers are supplied. After a rejection not even the next row
cursor is consumed. The last natural number is instrumentation only. -/
def rows (A W d k Q : ℕ) (c : Config) (bs xs : List Bool) :
    ℕ → List Bool → List Bool → Bool → Running → ℕ → (Bool × Running) × ℕ
  | 0, _, _, _, p, g => ((true,p),g)
  | n+1, idx, rem, go, p, g =>
    let i := advance A go idx rem
    let t := single (edge (deliver W)) A d k Q c bs xs idx i.active (clear W,true,0)
    let a := t.1.2.1
    let z := commit p a.1.1 (a.1.2.cost + a.2)
    let f := g + (t.2 + i.cost + t.1.2.2.2)
    if t.1.1 then rows A W d k Q c bs xs n i.next i.left t.1.1 z f
    else ((false,z),f)

def charge (A k x : ℕ) (a : RowComparisons.Work) (p : Reads) :=
  fee A p + nodeCost A k*a.evaluations + stepCost A*a.rows + 23*pulses x a p

private theorem charge_step (A k x y : ℕ) (a : RowComparisons.Work) (p : Reads)
    (t : RowComparisons.Result) (b : Reads) :
    charge A k x a p + (fee A b + nodeCost A k*t.evaluations + stepCost A +
        23*mass (rowDelta y t b)) = charge A k (x+y) (a.charge t) (p.add b) := by
  simp only [charge, fee, pulses, mass, bank, rowDelta, Reads.add, RowComparisons.Work.charge]
  ring

theorem rows_live {kept visits is x a p y z b g}
    (r : Room A d k Q L) (size : d ≤ A)
    (st : Rows W d k bs (nodes hq) xs (L := L) kept visits is x a p y z b g)
    (start : ℕ) (order : Consecutive start is) (len : is.length ≤ L) (q : Running) :
    rows A W d k Q (config A d k Q L) bs xs is.length (word A start) (word A is.length)
      true q (charge A k x a p) = (rowsRun W d k bs (nodes hq) xs is q, charge A k y z b) := by
  induction st generalizing q start with
  | nil => rfl
  | @reject i is x a p t u c bad write =>
    have high : start+1 < 2^A := by rw [← order.head]; exact Nat.lt_of_le_of_lt i.isLt r.rows
    have rem : is.length+1 < 2^A := len.trans_lt r.rows
    rw [← order.head] at high ⊢
    simp only [List.length_cons, rows, advance_spec high rem,
      single_live r size c write.2.1, rowsRun, row_send c write.2.1,
      ite_eq_right bad, charge_step]
  | @pass i is x a p t u y z b g c ok write _ ih =>
    have high : start+1 < 2^A := by rw [← order.head]; exact Nat.lt_of_le_of_lt i.isLt r.rows
    have rem : is.length+1 < 2^A := len.trans_lt r.rows
    have tail : is.length ≤ L := (Nat.le_succ _).trans len
    have step := ih _ order.tail tail
    rw [← order.head] at step high ⊢
    simp only [List.length_cons, rows, advance_spec high rem, single_live r size c write.2.1,
      rowsRun, row_send c write.2.1, ok, ite_true, charge_step, step]

def walkLive (A W d k Q L : ℕ) (c : Config) (bs : List Bool) :
    ℕ → List Bool → Output k L → ℕ → Output k L × ℕ
  | 0, xs, p, g =>
    let t := rows A W d k Q c bs xs L (word A 0) c.rows true p.2 g
    ((if t.1.1 then decode d k L xs :: p.1 else p.1, commit t.1.2 (leafWords W t.1.1) 0), t.2)
  | n+1, xs, p, g =>
    let t := walkLive A W d k Q L c bs n (false :: xs) p g
    walkLive A W d k Q L c bs n (true :: xs) t.1 t.2

/-- Both subtrees share the same counters, including all rejection costs.
The `decode` closures retained as output are not further read here. -/
theorem tree_live {depth s a p v t z b u g}
    (r : Room A d k Q L) (size : d ≤ A)
    (st : Stored W d k bs (nodes hq) (L := L) depth xs s a p v t z b u g) (q : Output k L) :
    walkLive A W d k Q L (config A d k Q L) bs depth xs q (charge A k s.2 a p) =
      (tree W d k L bs (nodes hq) depth xs q, charge A k t.2 z b) := by
  induction st generalizing q with
  | leaf ok st _ =>
    have eq := rows_live r size st 0 (consecutive_range L) List.length_finRange.le q.2
    rw [List.length_finRange] at eq
    have row : (config A d k Q L).rows = word A L := rfl
    simp only [walkLive, row, eq, tree, visit, ok]
  | branch _ _ left right => simp only [walkLive, tree, left, right]

/-- Integer sizes are the unrolling parameters, not per-call addresses.
Every filtering index and node is produced internally. The stored output,
router charges and activation/address charges occupy separate fields. -/
def executeLive (A W d k Q L : ℕ) : Option (Output k L × ℕ) :=
  let p := prepare A d k Q L
  let a := setup (edge (deliver W) true) d (clear W,true,0)
  match a.1 with
  | some (_ :: bs) =>
    let t := walkLive A W d k Q L p.1 bs (width d k L) [] ([], fun _ => word W 0, 0) 0
    let u := a.2.1
    let r := ripple (u.1.1 .data) (t.1.2.1 .data) false
    some ((t.1.1.reverse, fun j => if j = Reg.data then r.1 else t.1.2.1 j,
      t.1.2.2 + u.1.2.cost + u.2 + r.2.2), t.2 + a.2.2.2 + p.2)
  | _ => none

#check setup_stream
#print axioms setup_stream
#check tree_live
#print axioms tree_live

end LeakyCovers.ErasureActivation
