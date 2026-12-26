module

public import IncrementCost

@[expose] public section
namespace LeakyCovers.RowRouter
open BinaryRow BinaryRadix BinaryVisitCost GrowingVisit VisitStorage IncrementCost
open BinaryRemainder

variable {d k L Q W : ℕ} {bs xs : List Bool} {sites : Fin Q → List Bool}

/-! An event source drives four bits, not an addressable array port. Each of
the eleven fixed lanes compares against its own constant and adds zero with
that enable as carry-in. Fanout and constants are wires. We charge all lanes,
even when idle, and fold every carry into the overflow wire. Lists of events
describe the stream, not a buffer required by the circuit. -/

abbrev Tag := Bool × Bool × Bool × Bool

/-- Fixed wiring at each source and lane. -/
def tag : Reg → Tag
  | .data        => (false, false, false, false)
  | .kept        => (false, false, false, true)
  | .visits      => (false, false, true,  false)
  | .rows        => (false, false, true,  true)
  | .evaluations => (false, true,  false, false)
  | .adds        => (false, true,  false, true)
  | .muls        => (false, true,  true,  false)
  | .comparisons => (false, true,  true,  true)
  | .requests    => (true,  false, false, false)
  | .cells       => (true,  false, false, true)
  | .copies      => (true,  false, true,  false)

structure Wire where
  bit : Bool
  cost : ℕ

def join (a b : Wire) : Wire := ⟨a.bit || b.bit, a.cost + b.cost + 1⟩

def diff (x y : Bool) : Wire := ⟨x ^^ y, 1⟩

def enable (a b : Tag) : Wire :=
  let z := join (join (diff a.1 b.1) (diff a.2.1 b.2.1))
    (join (diff a.2.2.1 b.2.2.1) (diff a.2.2.2 b.2.2.2))
  ⟨!z.bit, z.cost + 1⟩

theorem enable_tag (i j : Reg) : enable (tag i) (tag j) = ⟨decide (i = j), 8⟩ := by
  cases i <;> cases j <;> rfl

def lanes : List Reg :=
  [.data, .kept, .visits, .rows, .evaluations, .adds, .muls, .comparisons,
   .requests, .cells, .copies]

theorem all_lanes (i : Reg) : i ∈ lanes := by cases i <;> decide

/-- `j` labels a fixed physical lane. The only data-dependent input selecting
a target is `src`, which is never used to index `p`. -/
def drive (W : ℕ) (src : Tag) (p : Words) (j : Reg) : List Bool × Wire :=
  let e := enable src (tag j)
  let r := ripple (p j) (word W 0) e.bit
  (r.1, ⟨r.2.1, e.cost + r.2.2⟩)

/-- One streaming transition. Only the words and overflow bit persist;
the cost component is instrumentation, not part of the physical state. -/
def tick (W : ℕ) (s : Words × Wire) (src : Tag) : Words × Wire :=
  let z := drive W src s.1
  (fun j => (z j).1, lanes.foldr (fun j b => join (z j).2 b) s.2)

def clock (W : ℕ) (es : List Tag) (p : Words) : Words × Wire :=
  es.foldl (tick W) (p, ⟨false, 0⟩)

def rate (W : ℕ) := 55*W + 99

private theorem ripple_size (c : Bool) (len : xs.length = W) :
    (ripple xs (word W 0) c).1.length = W ∧ (ripple xs (word W 0) c).2.2 = 5*W := by
  induction xs generalizing W c with
  | nil => subst W; exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    subst W
    simp only [List.length_cons, word, Nat.zero_div, ripple, (ih _ rfl).1, (ih _ rfl).2,
      Nat.mul_succ, Nat.add_comm 5, and_self]

private theorem idle (len : xs.length = W) :
    ripple xs (word W 0) false = (xs, false, 5*W) := by
  induction xs generalizing W with
  | nil => subst W; rfl
  | cons x xs ih =>
    subst W
    cases x <;> simp [word, ripple, cell, ih rfl] <;> omega

private theorem collect (i : Reg) (f : Reg → Wire) (b : Bool) (c : ℕ)
    (atLane : ∀ j, f j = ⟨if i = j then b else false, c⟩) (r : Wire) (ls : List Reg) :
    ls.foldr (fun j a => join (f j) a) r =
      ⟨if i ∈ ls then b || r.bit else r.bit, (c+1)*ls.length + r.cost⟩ := by
  induction ls with
  | nil => simp
  | cons j ls ih =>
    rw [List.foldr_cons, ih]
    simp only [atLane, join, List.mem_cons, List.length_cons, Nat.mul_succ]
    congr 1
    · by_cases h : i = j <;> by_cases m : i ∈ ls <;> cases b <;> simp [h, m]
    · omega

private theorem stream (es : List Reg) (p : Words) (len : ∀ j, (p j).length = W) (r : Wire) :
    let t := tally W es p
    (es.map tag).foldl (tick W) (p, r) = (t.1, ⟨t.2.1 || r.bit, rate W * es.length + r.cost⟩) ∧
    t.2.2 = (5*W+1)*es.length := by
  induction es generalizing p r with
  | nil => simp [tally]
  | cons i es ih =>
    let a := ripple (p i) (word W 0) true
    let q := fun j => if i = j then a.1 else p j
    have size : a.1.length = W ∧ a.2.2 = 5*W := ripple_size true (len i)
    have words : (fun j => (drive W (tag i) p j).1) = q := by
      funext j
      by_cases h : i = j
      · subst j; simp only [drive, enable_tag, decide_true, q, a, ite_true]
      · simp only [drive, enable_tag, decide_eq_false h, idle (len j), q, ite_eq_right h]
    have flags (j : Reg) :
        (drive W (tag i) p j).2 = ⟨if i = j then a.2.1 else false, 8+5*W⟩ := by
      by_cases h : i = j
      · subst j
        simp only [drive, enable_tag, decide_true, ite_true, show
          (ripple (p i) (word W 0) true).2.2 = 5*W from size.2]
        rfl
      · simp only [drive, enable_tag, decide_eq_false h, idle (len j), ite_eq_right h]
    have qlen (j : Reg) : (q j).length = W := by unfold q; split <;> [exact size.1; exact len j]
    have action : tick W (p,r) (tag i) = (q, ⟨a.2.1 || r.bit, rate W + r.cost⟩) := by
      refine Prod.ext words ?_
      dsimp only [tick]
      rw [collect i (fun j => (drive W (tag i) p j).2) _ _ flags, ite_eq_left (all_lanes i)]
      rw [Wire.mk.injEq, show lanes.length = 11 from rfl]
      exact ⟨rfl, by unfold rate; ring⟩
    obtain ⟨recEq, fee⟩ := ih q qlen ⟨a.2.1 || r.bit, rate W + r.cost⟩
    simp only [List.map_cons, List.foldl_cons, action, recEq, tally, List.length_cons, Nat.mul_succ]
    constructor
    · refine Prod.ext rfl ?_
      change Wire.mk ((tally W es q).2.1 || (a.2.1 || r.bit)) _ =
        Wire.mk ((a.2.1 || (tally W es q).2.1) || r.bit) _
      rw [Bool.or_left_comm, Bool.or_assoc, Nat.add_assoc]
    · change a.2.2 + 1 + (tally W es q).2.2 = _
      rw [size.2, fee, Nat.add_comm (5*W+1)]

/-- Exact refinement, even on wraparound and at width zero. No promise about
the input events or the magnitude of their cumulative count is needed. -/
theorem clock_tally (es : List Reg) (p : Words) (len : ∀ j, (p j).length = W) :
    let t := tally W es p
    clock W (es.map tag) p = (t.1, ⟨t.2.1, rate W * es.length⟩) ∧
    t.2.2 = (5*W+1)*es.length := by
  simpa only [clock, Bool.or_false, Nat.add_zero] using stream es p len ⟨false, 0⟩

example :
    let r := clock 1 ([Reg.rows, .cells, .rows].map tag) (fun _ => [false])
    r.1 .cells = [true] ∧ r.1 .rows = [false] ∧ r.1 .copies = [false] ∧
    r.2.bit = true ∧ r.2.cost = 462 := by decide

/-! Use the actual short-circuit row source. The relation is indexed by
the gate count returned by `clock`, not by the old one-adder price. -/

def rowClock (W d k : ℕ) (bs : List Bool) (sites : Fin Q → List Bool) (xs : List Bool)
    (i : Fin L) := clock W ((rowEvents d k bs sites xs i).map tag) (fun _ => word W 0)

/-- Feed the routed words directly into the cumulative adders. Retain the
eleven final carries as separate outputs, as in `VisitStorage.Writes`. -/
def writeRow (W d k : ℕ) (bs : List Bool) (sites : Fin Q → List Bool) (xs : List Bool)
    (i : Fin L) (p : Words) : Words × Bool × (Reg → Bool) × ℕ :=
  let r := rowClock W d k bs sites xs i
  let a := fun j => ripple (p j) (r.1 j) false
  (fun j => (a j).1, r.2.bit, fun j => (a j).2.1, r.2.cost + ∑ j, (a j).2.2)

theorem row_clock_spec {i : Fin L} {t b} (check : Check d k bs sites xs i t b)
    (fit : Fits W (rowDelta (test d k bs sites xs i).2 t b)) :
    rowClock W d k bs sites xs i = (encode W (rowDelta (test d k bs sites xs i).2 t b),
      ⟨false, rate W * (rowEvents d k bs sites xs i).length⟩) := by
  have s := (clock_tally (rowEvents d k bs sites xs i) (fun _ => word W 0)
    (fun _ => word_length W 0)).1
  rw [row_spec check fit] at s
  exact s

theorem write_spec {i : Fin L} {t b} {p z : Bank} (check : Check d k bs sites xs i t b)
    (write : Writes W p (rowDelta (test d k bs sites xs i).2 t b) z) :
    writeRow W d k bs sites xs i (encode W p) = (encode W z, false, fun _ => false,
      rate W * (rowEvents d k bs sites xs i).length + 55*W) := by
  rw [writeRow, row_clock_spec check write.2.1]
  simp only [encode, write.2.2.2, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [← gates_eq W]
  rfl

def RoutedRow (W d k : ℕ) (bs : List Bool) (sites : Fin Q → List Bool) (xs : List Bool)
    (i : Fin L) (g : ℕ) : Prop :=
  ∃ t b, let inc := rowDelta (test d k bs sites xs i).2 t b
         Check d k bs sites xs i t b ∧ Fits W inc ∧
         rowClock W d k bs sites xs i = (encode W inc, ⟨false, g⟩) ∧
         ∀ p z, Writes W p inc z → writeRow W d k bs sites xs i (encode W p) =
           (encode W z, false, fun _ => false, g + 55*W)

theorem route_row {i : Fin L} {g : ℕ} (src : Built W d k bs sites xs i g) :
    let n := (rowEvents d k bs sites xs i).length
    RoutedRow W d k bs sites xs i (rate W * n) ∧ g = (5*W+1)*n := by
  obtain ⟨t, b, check, fit, val⟩ := src
  have s := clock_tally (rowEvents d k bs sites xs i) (fun _ => word W 0)
    (fun _ => word_length W 0)
  dsimp only at s
  rw [val] at s
  exact ⟨⟨t, b, check, fit, s.1, fun _ _ => write_spec check⟩, s.2⟩

inductive RoutedRows (W d k : ℕ) (bs : List Bool) (sites : Fin Q → List Bool) (xs : List Bool) :
    List (Fin L) → ℕ → Prop where
  | nil : RoutedRows W d k bs sites xs [] 0
  | reject {i is g} : (test d k bs sites xs i).1 ≠ true → RoutedRow W d k bs sites xs i g →
      RoutedRows W d k bs sites xs (i :: is) g
  | pass {i is g f} : (test d k bs sites xs i).1 = true → RoutedRow W d k bs sites xs i g →
      RoutedRows W d k bs sites xs is f → RoutedRows W d k bs sites xs (i :: is) (g+f)

inductive RoutedTree (W d k L : ℕ) (bs : List Bool) (sites : Fin Q → List Bool) :
    ℕ → List Bool → ℕ → Prop where
  | leaf {xs g ok} : RoutedRows W d k bs sites xs (List.finRange L) g →
      (history bs sites (decode d k L xs) (List.finRange L) 0).1 = ok →
      Fits W (leafDelta ok) → leafWords W ok = encode W (leafDelta ok) →
      RoutedTree W d k L bs sites 0 xs g
  | branch {n xs g f} : RoutedTree W d k L bs sites n (false :: xs) g →
      RoutedTree W d k L bs sites n (true :: xs) f → RoutedTree W d k L bs sites (n+1) xs (g+f)

private theorem route_rows {is : List (Fin L)} {g : ℕ} (r : LocalRows W d k bs sites xs is g) :
    ∃ n, RoutedRows W d k bs sites xs is (rate W * n) ∧ g = (5*W+1)*n := by
  induction r with
  | nil => exact ⟨0, .nil, rfl⟩
  | reject fail src =>
    obtain ⟨row, eq⟩ := route_row src
    exact ⟨_, .reject fail row, eq⟩
  | pass ok src _ ih =>
    obtain ⟨row, eq⟩ := route_row src
    obtain ⟨n, rest, cost⟩ := ih
    exact ⟨_ + n, by rw [Nat.mul_add]; exact .pass ok row rest,
      by rw [Nat.mul_add, eq, cost]⟩

/-- The count includes each terminating rejection. No padding to the
worst-case row count, and no assumption that the tree has positive depth. -/
theorem route_tree {depth g : ℕ} (r : LocalTree W d k L bs sites depth xs g) :
    ∃ n, RoutedTree W d k L bs sites depth xs (rate W * n) ∧ g = (5*W+1)*n := by
  induction r with
  | leaf rows ok fit wires =>
    obtain ⟨n, hs, eq⟩ := route_rows rows
    exact ⟨n, .leaf hs ok fit wires, eq⟩
  | branch _ _ left right =>
    obtain ⟨n, l, le⟩ := left
    obtain ⟨m, r, re⟩ := right
    exact ⟨n + m, by rw [Nat.mul_add]; exact .branch l r, by rw [Nat.mul_add, le, re]⟩

/-! Modulus search: emit a pulse per pivot test, XOR and inspected
remainder bit, stopping the zero test, divisor loop and search separately. -/

def zeroEvents : List Bool → List Reg
  | [] => []
  | true :: _ => [.data]
  | false :: ys => .data :: zeroEvents ys

def divisionEvents (x y : List Bool) : List Reg :=
  cancelEvents y (x.length - y.length) x ++ zeroEvents (remainder x y).1

def trialEvents (x : List Bool) : List (List Bool) → List Reg
  | [] => []
  | y :: ys => divisionEvents x y ++ if (zeroRemainder x y).1 then [] else trialEvents x ys

def searchEvents (ys : List (List Bool)) : List (List Bool) → List Reg
  | [] => []
  | x :: xs => trialEvents x ys ++ if (bitTrial x ys).1 then [] else searchEvents ys xs

def setupEvents (d : ℕ) := searchEvents (smallTails (d/2)) ((tails d).map (true :: ·))

private theorem zero_eq (xs : List Bool) :
    zeroEvents xs = List.replicate (allZero xs).2 Reg.data := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [zeroEvents, allZero, ih, List.replicate_succ]

private theorem division_eq (x y : List Bool) :
    divisionEvents x y = List.replicate (zeroRemainder x y).2 Reg.data := by
  simp only [divisionEvents, zeroRemainder, remainder, zero_eq, IncrementCost.cancel_eq, List.replicate_add]

private theorem trial_eq (x : List Bool) (ys : List (List Bool)) :
    trialEvents x ys = List.replicate (bitTrial x ys).2 Reg.data := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rw [trialEvents, bitTrial, division_eq]
    split
    · exact List.append_nil _
    · dsimp only
      rw [ih, Nat.add_comm, List.replicate_add]

private theorem search_eq (ys xs : List (List Bool)) :
    searchEvents ys xs = List.replicate (bitScan ys xs).2 Reg.data := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [searchEvents, bitScan, trial_eq]
    split
    · exact List.append_nil _
    · rw [ih, List.replicate_add]

def setupWords (W n : ℕ) : Words := fun j => if Reg.data = j then word W n else word W 0

private theorem data_tally (n x : ℕ) (fit : x+n < 2^W) :
    tally W (List.replicate n Reg.data) (setupWords W x) =
      (setupWords W (x+n), false, (5*W+1)*n) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have inc : ripple (word W x) (word W 0) true = (word W (x+1), false, 5*W) :=
      ripple_word _ _ _ _ (by simp only [Bool.toNat_true, Nat.add_zero]; omega)
    have next : (fun j => if Reg.data = j then word W (x+1) else setupWords W x j) =
        setupWords W (x+1) := by
      funext j
      by_cases h : Reg.data = j <;> simp [setupWords, h]
    rw [List.replicate_succ, tally, show setupWords W x .data = word W x from rfl, inc]
    simp only [next, ih (x+1) (by omega), Bool.false_or, Nat.mul_succ]
    rw [show x + 1 + n = x + (n+1) by omega, Nat.add_comm (5*W+1)]

def setupClock (W d : ℕ) := clock W ((setupEvents d).map tag) (fun _ => word W 0)

/-- The setup input is only the degree. The numerical subtotal appears
in the specification, not in the source of the stream. -/
theorem setup_spec (fit : (findBits d).2 < 2^W) :
    setupClock W d = (setupWords W (findBits d).2, ⟨false, rate W * (findBits d).2⟩) := by
  have src : setupEvents d = List.replicate (findBits d).2 Reg.data := search_eq ..
  have init : (fun _ : Reg => word W 0) = setupWords W 0 := by funext j; simp [setupWords]
  have t := (clock_tally (setupEvents d) (fun _ => word W 0) (fun _ => word_length W 0)).1
  rw [src, List.length_replicate, init, data_tally _ _ (by simpa only [Nat.zero_add] using fit),
    Nat.zero_add] at t
  rw [setupClock, src, init]
  exact t

def pulses (x : ℕ) (a : RowComparisons.Work) (p : Reads) := mass (bank x 0 0 a p)

/-- Transfer directly from a stored DFS, allowing nonzero starting counters.
Only row events drive the router; the two leaf inputs are already wires. -/
theorem route_stored {depth s a p v t z r u fee}
    (st : Stored W d k bs sites (L := L) depth xs s a p v t z r u fee) :
    ∃ n, RoutedTree W d k L bs sites depth xs (rate W*n) ∧
      pulses s.2 a p + n = pulses t.2 z r := by
  obtain ⟨g, tree, cost⟩ := stored_cost st
  obtain ⟨n, routed, eq⟩ := route_tree tree
  refine ⟨n, routed, ?_⟩
  unfold meter price at cost
  rw [eq, ← Nat.mul_add] at cost
  exact Nat.eq_of_mul_eq_mul_left (by omega) cost

/-- One common witness for the cumulative writes, routed row increments,
setup counter, final addition and ordered output. The final adder takes its
first operand directly from the data lane of the setup circuit. -/
def Routed (hq : Q ≤ 2^d) (k L W G extra n : ℕ) : Prop :=
  ∃ (J : Type) (_ : Field J) (_ : Fintype J) (_ : DecidableEq J)
    (size : Fintype.card J = 2^d) (m : Codec J d) (nodes : Fin Q ↪ J)
    (s : State k L) (b : Reads),
    let w := width d k L
    let sites := fun i : Fin Q => (alphabet d (Fin.castLE hq i)).val
    let t := BinaryRadix.canonical hq k L
    let a := HistoryFilter.generate nodes (m.rank size) k L
    let r := (RowComparisons.generate nodes (m.rank size) k L).2
    let setup := (findBits d).2
    let bill := gates W * (r.rows + 2^w)
    Stored W d k m.bs sites w [] ([], 0) ⟨0,0,0,0,0⟩ Reads.zero 0 s r b (2^w) bill ∧
    RoutedTree W d k L m.bs sites w [] (rate W*n) ∧ n = pulses s.2 r b ∧
    Fits W (stateBank s r b (2^w)) ∧ setup < 2^W ∧ t.2 < 2^W ∧
    setupClock W d = (setupWords W setup, ⟨false, rate W * setup⟩) ∧
    ripple ((setupClock W d).1 .data) (word W s.2) false = (word W t.2, false, 5*W) ∧
    t = (some s.1.reverse, setup + s.2) ∧ s.1.reverse = a.kept.map m.encode ∧
    r.rows = a.rows ∧ G = total d t.2 r.rows b s.1.reverse ∧ extra = bill + 5*W

def eventFactor (Q k : ℕ) := 1+Q+Q*k+Q*k+Q.choose 2

def charge (W d n : ℕ) := rate W*n + (setupClock W d).2.cost

/-- Count the search pulses *inside* the same bound as the row pulses:
the original generation charge already contains the setup data operations. -/
theorem recorded_routing {hq : Q ≤ 2^d} {G extra : ℕ} (st : Recorded hq k L W G extra) :
    ∃ n, Routed hq k L W G extra n ∧
      charge W d n = rate W * (n + (findBits d).2) ∧
      n + (findBits d).2 ≤ eventFactor Q k * G := by
  obtain ⟨J, _, _, _, size, m, nodes, s, b, _, stored, fit, eq, out, count, cost,
    small, last, add, fee⟩ := st
  let r := (RowComparisons.generate nodes (m.rank size) k L).2
  have valid : r.Valid Q k := (RowComparisons.generate_spec nodes (m.rank size) k L).2.2.2
  obtain ⟨n, tree, totalEq⟩ := route_stored stored
  have pulseEq : n = pulses s.2 r b := by
    simpa only [show pulses 0 ⟨0,0,0,0,0⟩ Reads.zero = 0 from rfl, Nat.zero_add] using totalEq
  have setup := setup_spec small
  refine ⟨n, ⟨J, inferInstance, inferInstance, inferInstance, size, m, nodes, s, b,
    stored, tree, pulseEq, fit, small, last, setup, ?_, eq, out, count, cost, fee⟩, ?_, ?_⟩
  · rw [setup]
    exact add
  · rw [charge, setup, Nat.mul_add]
  have base : (findBits d).2 + s.2 + (b.cells+b.copies) + b.requests + r.rows ≤ G := by
    have leaves : 0 < 2^width d k L := Nat.pow_pos (by decide)
    rw [cost, eq]
    unfold total
    dsimp only [r]
    omega
  have rows : r.rows ≤ G := by omega
  have ev := valid.1.trans (Nat.mul_le_mul_right Q rows)
  have ad := valid.2.1.trans_le (Nat.mul_le_mul_right k ev)
  have mu := valid.2.2.1.trans_le (Nat.mul_le_mul_right k ev)
  have cmp := valid.2.2.2.1.trans (Nat.mul_le_mul_right _ rows)
  simp only [pulseEq, pulses, mass, bank, eventFactor, Nat.add_mul, Nat.one_mul]
  rw [Nat.mul_comm Q G, Nat.mul_comm (Q*k) G, Nat.mul_comm (Q.choose 2) G,
    ← Nat.mul_assoc G Q k]
  omega

open Filter GrowingErosion

private theorem rate_bound {l : ℕ} (large : 10 ≤ l) (len : W ≤ 2^l)
    (nodes : Q ≤ 2^l) (cols : k ≤ 2^l) (pairs : Q.choose 2 ≤ 2^l) :
    1 + rate W * eventFactor Q k ≤ 2^(4*l) := by
  let N := 2^l
  have big : 1024 ≤ N := Nat.pow_le_pow_right (by decide : 0 < 2) large
  have sq : N ≤ N*N := Nat.le_mul_of_pos_left _ (by omega)
  have m : Q*k ≤ N*N := Nat.mul_le_mul nodes cols
  have f : rate W ≤ 56*N := by unfold rate; change W ≤ N at len; omega
  have e : eventFactor Q k ≤ 5*(N*N) := by
    unfold eventFactor
    change Q ≤ N at nodes
    change Q.choose 2 ≤ N at pairs
    omega
  have cube : 1 ≤ N^3 := Nat.one_le_pow _ _ (by omega)
  calc
    _ ≤ 1 + 56*N*(5*(N*N)) := Nat.add_le_add_left (Nat.mul_le_mul f e) _
    _ ≤ 1024*N^3 := by nlinarith
    _ ≤ N*N^3 := Nat.mul_le_mul_right _ big
    _ = _ := by rw [← pow_succ', Nat.mul_comm 4, pow_mul]

/-- Replace the idealized local tally by the full eleven-lane circuit and
construct the setup subtotal too. The cumulative writes and setup addition
are still charged separately. The `w+12*l` exponent need not increase. -/
theorem eventual_routing (C : ℕ) {a : ℝ} (ap : 0 ≤ a) (al : a < 1/2) :
    ∀ᶠ l : ℕ in atTop, ∃ (hq : q l ≤ 2^(l-1)) (G extra n : ℕ),
      let d := l-1
      let w := width d (h l) (steps C a l)
      let W := w + 6*l + 1
      let bill := G + extra + charge W d n
      Accounted hq (h l) (steps C a l) G ∧ Recorded hq (h l) (steps C a l) W G extra ∧
      Routed hq (h l) (steps C a l) W G extra n ∧ W ≤ 2^l ∧
      charge W d n = (55*W+99) * (n + (findBits d).2) ∧
      n + (findBits d).2 ≤ eventFactor (q l) (h l) * G ∧
      bill ≤ 2^(w+12*l) ∧ bill ≤ 2^(removed C a l / 8) ∧
      ∀ N : ℕ, 2^l ≤ N → bill^2 * 2^(N - removed C a l + 1) ≤ 2^(N - target C a l / 4) := by
  filter_upwards [eventual_storage C ap al, eventual_conditions C ap al, eventually_ge_atTop 10,
    overhead 16, (stages_grow C ap al).eventually (eventually_ge_atTop 12)]
    with l st ok large cheap enough
  obtain ⟨hq, G, extra, acc, stored, len, _, joint, _, _⟩ := st
  obtain ⟨n, routed, cost, pulsesBound⟩ := recorded_routing stored
  let w := width (l-1) (h l) (steps C a l)
  let W := w + 6*l + 1
  have pool : M l ≤ 2^l := Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
  have pairs : (q l).choose 2 ≤ M l := by have := ok.collisions; omega
  have cols : h l + 1 ≤ q l := (Nat.le_mul_of_pos_left _ (by omega : 0 < 16*l)).trans cheap
  have f := rate_bound large len (hq.trans pool) ((Nat.le_succ _).trans (cols.trans
    (hq.trans pool))) (pairs.trans pool)
  have bound : G + extra + charge W (l-1) n ≤ 2^(w+12*l) := by
    calc
      _ ≤ (1 + rate W * eventFactor (q l) (h l)) * (G + extra) := by
        rw [cost, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (pulsesBound.trans
          (Nat.mul_le_mul_left _ (Nat.le_add_right ..)))) _
      _ ≤ 2^(4*l) * 2^(w+8*l) := Nat.mul_le_mul f joint
      _ = _ := by rw [← pow_add]; congr 1; omega
  have cheap' : 8*(2*l)*(h l+1) ≤ q l := by rw [← Nat.mul_assoc]; exact cheap
  have scale : 8*(2*l*((h l+1)*steps C a l)) ≤ removed C a l := by
    simpa only [removed, Nat.mul_assoc] using Nat.mul_le_mul_right (steps C a l) cheap'
  have room : w + 12*l ≤ 2*l*((h l+1)*steps C a l) := by
    have twelve : 12 ≤ (h l+1)*steps C a l := enough.trans (Nat.le_mul_of_pos_left _ (by omega))
    unfold w width
    rw [Nat.mul_assoc (l-1), Nat.mul_comm 12, Nat.mul_assoc 2, Nat.two_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.sub_le ..)) (Nat.mul_le_mul_left _ twelve)
  refine ⟨hq, G, extra, n, acc, stored, routed, len, cost, pulsesBound, bound,
    bound.trans (Nat.pow_le_pow_right (by decide) (by omega)), ?_⟩
  intro N hn
  have rem : removed C a l ≤ 2^l := (IteratedErosion.rounded_size (s := target C a l)
    ok.positive).1.trans ((Nat.le_add_right _ _).trans ok.space)
  have saving : 2*(2*l*((h l+1)*steps C a l)) + target C a l / 4 + 1 ≤ removed C a l :=
    IteratedErosion.schedule_gap ok.positive ok.scale ok.large cheap'
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left bound 2)).trans
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end LeakyCovers.RowRouter
