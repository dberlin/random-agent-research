module

public import RowRouter
public import UnusedMap

@[expose] public section
namespace LeakyCovers.ErasureSource
open BinaryRow BinaryRadix BinaryVisitCost GrowingVisit VisitStorage IncrementCost RowRouter
open BinaryRemainder

/-! A single pass over the operands produces both the result and the pulses.
`emit` can be any state transition: there is no trace buffer and no call
to a numerical cost function. Event lists occur only in the specifications. -/

variable {d k L Q W : ℕ} {bs xs : List Bool} {sites : Fin Q → List Bool}

section Stream
variable {α : Type} (emit : α → Reg → α)

def xorRun : List Bool → List Bool → α → List Bool × α
  | [], ys, s => (ys, s)
  | _ :: _, [], s => ([], s)
  | b :: us, x :: vs, s =>
    let t := xorRun us vs (emit s .data)
    ((x ^^ b) :: t.1, t.2)

def cancelRun (us : List Bool) : ℕ → List Bool → α → List Bool × α
  | 0, vs, s => (vs, s)
  | _+1, [], s => ([], s)
  | n+1, false :: vs, s => cancelRun us n vs (emit s .data)
  | n+1, true :: vs, s =>
    let t := xorRun emit us vs (emit s .data)
    cancelRun us n t.1 t.2

def productRun (us : List Bool) : List Bool → α → List Bool × α
  | [], s => (List.replicate us.length false, s)
  | false :: vs, s =>
    let t := productRun us vs (emit s .data)
    (false :: t.1, t.2)
  | true :: vs, s =>
    let t := productRun us vs (emit s .data)
    let u := xorRun emit us t.1 t.2
    (false :: u.1, u.2)

def multiply (bs us vs : List Bool) (s : α) :=
  let t := productRun emit us vs s
  cancelRun emit bs (t.1.length - bs.length) t.1 t.2

private theorem xor_run (us vs : List Bool) (s : α) :
    xorRun emit us vs s = ((xorFront us vs).1, (xorEvents us vs).foldl emit s) := by
  induction us generalizing vs s with
  | nil => rfl
  | cons b us ih => cases vs <;> simp [xorRun, xorFront, xorEvents, ih]

private theorem cancel_run (us vs : List Bool) (n : ℕ) (s : α) :
    cancelRun emit us n vs s = ((cancel us n vs).1, (cancelEvents us n vs).foldl emit s) := by
  induction n generalizing vs s with
  | zero => rfl
  | succ n ih =>
    cases vs with
    | nil => rfl
    | cons b vs => cases b <;> simp [cancelRun, cancel, cancelEvents, xor_run, ih]

private theorem product_run (us vs : List Bool) (s : α) :
    productRun emit us vs s =
      ((BinaryProduct.rows us vs).1, (productEvents us vs).foldl emit s) := by
  induction vs generalizing s with
  | nil => rfl
  | cons b vs ih => cases b <;> simp [productRun, BinaryProduct.rows, productEvents, ih, xor_run]

private theorem mul_run (bs us vs : List Bool) (s : α) :
    multiply emit bs us vs s =
      ((BinaryProduct.mul bs us vs).1, (mulEvents bs us vs).foldl emit s) := by
  simp only [multiply, product_run, cancel_run, BinaryProduct.mul, remainder, mulEvents,
    List.foldl_append]

def zeroRun : List Bool → α → Bool × α
  | [], s => (true, s)
  | true :: _, s => (false, emit s .data)
  | false :: us, s => zeroRun us (emit s .data)

def trialRun (x : List Bool) : List (List Bool) → α → Bool × α
  | [], s => (true, s)
  | y :: ys, s =>
    let t := cancelRun emit y (x.length - y.length) x s
    let u := zeroRun emit t.1 t.2
    if u.1 then (false, u.2) else trialRun x ys u.2

def searchRun (ys : List (List Bool)) : List (List Bool) → α → Option (List Bool) × α
  | [], s => (none, s)
  | x :: us, s =>
    let t := trialRun emit x ys s
    if t.1 then (some x, t.2) else searchRun ys us t.2

def setup (d : ℕ) (s : α) :=
  searchRun emit (smallTails (d/2)) ((tails d).map (true :: ·)) s

private theorem zero_run (us : List Bool) (s : α) :
    zeroRun emit us s = ((allZero us).1, (zeroEvents us).foldl emit s) := by
  induction us generalizing s with
  | nil => rfl
  | cons b us ih => cases b <;> simp [zeroRun, allZero, zeroEvents, ih]

private theorem trial_run (x : List Bool) (ys : List (List Bool)) (s : α) :
    trialRun emit x ys s = ((bitTrial x ys).1, (trialEvents x ys).foldl emit s) := by
  induction ys generalizing s with
  | nil => rfl
  | cons y ys ih =>
    simp only [trialRun, cancel_run, zero_run, bitTrial, trialEvents, divisionEvents,
      zeroRemainder, remainder, List.foldl_append]
    by_cases z : (allZero (cancel y (x.length - y.length) x).1).1 = true <;> simp [z, ih]

theorem source_setup (d : ℕ) (s : α) :
    setup emit d s = ((findBits d).1, (setupEvents d).foldl emit s) := by
  unfold setup findBits setupEvents
  generalize (tails d).map (true :: ·) = us
  induction us generalizing s with
  | nil => rfl
  | cons x us ih =>
    simp only [searchRun, trial_run, searchEvents, bitScan, List.foldl_append]
    split <;> simp [ih]

def load : List Bool → ℕ → ℕ → List Bool → α → List Bool × α
  | [], _, _, acc, s => (acc, s)
  | _ :: us, n+1, r, acc, s => load us n r acc (emit s .cells)
  | _ :: _, 0, 0, acc, s => (acc, s)
  | b :: us, 0, r+1, acc, s => load us 0 r (b :: acc) (emit (emit s .cells) .copies)

def fetch (d : ℕ) (xs : List Bool) (i : Fin L) (j : Fin (k+1)) (s : α) :=
  load emit xs (offset d i j) d [] (emit s .requests)

def evaluate (d : ℕ) (xs bs x : List Bool) (i : Fin L) :
    (n : ℕ) → (Fin (n+1) → Fin (k+1)) → α → List Bool × α
  | 0, js, s => fetch emit d xs i (js 0) s
  | n+1, js, s =>
    let t := evaluate d xs bs x i n (fun j => js j.succ) s
    let p := multiply emit bs t.1 x (emit t.2 .muls)
    let a := fetch emit d xs i (js 0) p.2
    xorRun emit p.1 a.1 (emit a.2 .adds)

private theorem load_run (us : List Bool) (n r : ℕ) (acc : List Bool) (s : α) :
    load emit us n r acc s = (readWord us n r acc, (readEvents us n r).foldl emit s) := by
  induction us generalizing n r acc s with
  | nil => rfl
  | cons b us ih =>
    cases n with
    | succ n => exact ih ..
    | zero => cases r with
      | zero => rfl
      | succ r => exact ih ..

private theorem fetch_run (d : ℕ) (xs : List Bool) (i : Fin L) (j : Fin (k+1)) (s : α) :
    fetch emit d xs i j s = (decode d k L xs i j, (fetchEvents d xs i j).foldl emit s) :=
  load_run ..

theorem source_eval (d : ℕ) (xs bs x : List Bool) (i : Fin L) (n : ℕ)
    (js : Fin (n+1) → Fin (k+1)) (s : α) :
    evaluate emit d xs bs x i n js s =
      ((horner bs x n (decode d k L xs i ∘ js)).1,
        (evalEvents d xs bs x i n js).foldl emit s) := by
  induction n with
  | zero => exact fetch_run ..
  | succ n ih =>
    simp only [evaluate, ih, mul_run, fetch_run, xor_run, horner, BinaryProduct.add,
      evalEvents, List.foldl_append, List.foldl_cons, Function.comp_def]

def compareRun : List Bool → List Bool → α → Bool × α
  | [], [], s => (true, s)
  | [], _ :: _, s | _ :: _, [], s => (false, s)
  | b :: us, c :: vs, s =>
    let t := emit (emit s .data) .data
    if b ^^ c then (false, t) else compareRun us vs t

def probeRun (x : List Bool) : List (List Bool) → α → Bool × α
  | [], s => (true, s)
  | y :: ys, s =>
    let t := compareRun emit x y (emit s .comparisons)
    if t.1 then (false, t.2) else probeRun x ys t.2

def scanRun (d k : ℕ) (bs : List Bool) (sites : Fin Q → List Bool) (xs : List Bool)
    (i : Fin L) : List (Fin Q) → List (List Bool) → α → Bool × α
  | [], _, s => (true, s)
  | j :: js, seen, s =>
    let v := evaluate (k := k) emit d xs bs (sites j) i k id (emit s .evaluations)
    let t := probeRun emit v.1 seen v.2
    if t.1 then scanRun d k bs sites xs i js (v.1 :: seen) t.2 else (false, t.2)

def rowRun (d k : ℕ) (bs : List Bool) (sites : Fin Q → List Bool) (xs : List Bool)
    (i : Fin L) (s : α) :=
  let t := emit s .rows
  if Q ≤ 1 then (true, t) else scanRun emit d k bs sites xs i (List.finRange Q) [] t

private theorem compare_run (us vs : List Bool) (s : α) :
    compareRun emit us vs s = ((same us vs).1, (sameEvents us vs).foldl emit s) := by
  induction us generalizing vs s with
  | nil => cases vs <;> rfl
  | cons b us ih =>
    cases vs with
    | nil => rfl
    | cons c vs =>
      simp only [compareRun, same, sameEvents, List.foldl_cons]
      split <;> simp [ih]

private theorem probe_run (x : List Bool) (ys : List (List Bool)) (s : α) :
    probeRun emit x ys s = ((fresh x ys).1, (probeEvents x ys).foldl emit s) := by
  induction ys generalizing s with
  | nil => rfl
  | cons y ys ih =>
    simp only [probeRun, compare_run, fresh, probeEvents, List.foldl_cons, List.foldl_append]
    split <;> simp [ih]

private theorem scan_run (i : Fin L) (js : List (Fin Q)) (seen : List (List Bool)) (s : α) :
    scanRun emit d k bs sites xs i js seen s =
      ((scan bs sites (decode d k L xs i) js seen).1,
        (scanEvents d k bs sites xs i js seen).foldl emit s) := by
  induction js generalizing seen s with
  | nil => rfl
  | cons j js ih =>
    simp only [scanRun, source_eval, Function.comp_id, probe_run, scan, scanEvents,
      List.foldl_cons, List.foldl_append]
    split <;> simp [ih]

/-- Simultaneous equality of the branch decision and the chronological stream,
including a failed final comparison, with arbitrary initial sink state. -/
theorem source_row (d k : ℕ) (bs : List Bool) (sites : Fin Q → List Bool) (xs : List Bool)
    (i : Fin L) (s : α) :
    rowRun emit d k bs sites xs i s =
      ((test d k bs sites xs i).1, (rowEvents d k bs sites xs i).foldl emit s) := by
  simp only [rowRun, test, checkRow, rowEvents, List.foldl_cons]
  split
  · rfl
  · exact scan_run ..

end Stream

/-! Each `emit` site drives one of eleven request lines, not a caller-supplied
address. For each of four bits, AND each request with a fixed code bit, then
OR into a zero-initialized chain. Charge every gate, including those with
constant inputs. The one-hot request itself is a constant at each site.
This does not price the control circuit that activates that site or the
address logic behind a load. -/

def line (req bit : Reg → Bool) : Wire :=
  lanes.foldr (fun j w => join ⟨req j && bit j, 1⟩ w) ⟨false, 0⟩

def bus (req : Reg → Bool) : Tag × ℕ :=
  let a := line req (fun j => (tag j).1)
  let b := line req (fun j => (tag j).2.1)
  let c := line req (fun j => (tag j).2.2.1)
  let e := line req (fun j => (tag j).2.2.2)
  ((a.bit,b.bit,c.bit,e.bit), a.cost+b.cost+c.cost+e.cost)

def request (i : Reg) : Reg → Bool := fun j => decide (i = j)

theorem bus_spec (i : Reg) : bus (request i) = (tag i, 88) := by
  cases i <;> rfl

abbrev Local := (Words × Wire) × ℕ

def send (W : ℕ) (s : Local) (i : Reg) : Local :=
  let t := bus (request i)
  (tick W s.1 t.1, s.2+t.2)

def clear (W : ℕ) : Local := ((fun _ => word W 0, ⟨false,0⟩), 0)

private theorem send_spec (W : ℕ) (es : List Reg) (s : Local) :
    es.foldl (send W) s = ((es.map tag).foldl (tick W) s.1, s.2 + 88*es.length) := by
  induction es generalizing s with
  | nil => rfl
  | cons i es ih =>
    rw [List.foldl_cons, ih]
    simp only [send, bus_spec, List.map_cons, List.foldl_cons, List.length_cons, Nat.mul_succ]
    rw [Nat.add_assoc, Nat.add_comm 88]

def unitCost (W : ℕ) := rate W + 88

theorem setup_send (small : (findBits d).2 < 2^W) :
    setup (send W) d (clear W) =
      ((findBits d).1, (setupWords W (findBits d).2, ⟨false,rate W*(findBits d).2⟩),
        88*(findBits d).2) := by
  have eq := setup_spec small
  have t := (clock_tally (setupEvents d) (fun _ => word W 0) (fun _ => word_length W 0)).1
  have len : (setupEvents d).length = (findBits d).2 := by
    unfold setupClock at eq
    have e := congrArg (fun z : Words × Wire => z.2.cost) (t.symm.trans eq)
    exact Nat.eq_of_mul_eq_mul_left (by unfold rate; omega) e
  rw [source_setup, send_spec, len]
  simp only [clear, Nat.zero_add]
  exact Prod.ext rfl (Prod.ext eq rfl)

/-- `mass` is used only on the specification side. No count, row total,
or success bit is supplied to the source. -/
theorem row_send {i : Fin L} {t b} (c : Check d k bs sites xs i t b)
    (fit : Fits W (rowDelta (test d k bs sites xs i).2 t b)) :
    let inc := rowDelta (test d k bs sites xs i).2 t b
    rowRun (send W) d k bs sites xs i (clear W) =
      ((test d k bs sites xs i).1, (encode W inc, ⟨false, rate W * mass inc⟩), 88 * mass inc) := by
  have eq := row_clock_spec c fit
  have e := (clock_tally (rowEvents d k bs sites xs i) (fun _ => word W 0)
    (fun _ => word_length W 0)).2
  rw [IncrementCost.row_spec c fit] at e
  have len := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 5*W+1) e.symm
  rw [source_row, send_spec, len]
  rw [len] at eq
  simp only [clear, Nat.zero_add]
  exact Prod.ext rfl (Prod.ext eq rfl)

/-- Only the eleven words persist between writes. The cost field is
instrumentation. The `Writes` premises prove all discarded carries clear. -/
abbrev Running := Words × ℕ

def commit (p : Running) (inc : Words) (localGates : ℕ) : Running :=
  let r := fun j => ripple (p.1 j) (inc j) false
  (fun j => (r j).1, p.2 + localGates + ∑ j, (r j).2.2)

private theorem commit_spec {p inc z : Bank} (a g : ℕ) (r : Writes W p inc z) :
    commit (encode W p, a) (encode W inc) g = (encode W z, a + g + gates W) := by
  simp only [commit, encode, r.2.2.2, Finset.sum_const, Finset.card_univ, smul_eq_mul, gates]
  rfl

def rowsRun (W d k : ℕ) (bs : List Bool) (sites : Fin Q → List Bool) (xs : List Bool) :
    List (Fin L) → Running → Bool × Running
  | [], p => (true, p)
  | i :: is, p =>
    let t := rowRun (send W) d k bs sites xs i (clear W)
    let r := commit p t.2.1.1 (t.2.1.2.cost + t.2.2)
    if t.1 then rowsRun W d k bs sites xs is r else (false, r)

def balance (W x : ℕ) (a : RowComparisons.Work) (p : Reads) := unitCost W * pulses x a p

private theorem balance_step (W x y : ℕ) (a : RowComparisons.Work) (p : Reads)
    (t : RowComparisons.Result) (u : Reads) :
    balance W x a p + (rate W * mass (rowDelta y t u) + 88 * mass (rowDelta y t u)) =
      balance W (x+y) (a.charge t) (p.add u) := by
  rw [← Nat.add_mul]
  unfold balance unitCost
  rw [← Nat.mul_add]
  congr 1
  simp only [pulses, bank, rowDelta, mass, RowComparisons.Work.charge, Reads.add]
  omega

theorem source_rows {kept v is x a p y z r g}
    (st : Rows W d k bs sites xs (L := L) kept v is x a p y z r g) (f : ℕ) :
    rowsRun W d k bs sites xs is (encode W (bank x kept v a p), f + balance W x a p) =
      ((history bs sites (decode d k L xs) is x).1, encode W (bank y kept v z r),
        f + g + balance W y z r) := by
  induction st generalizing f with
  | nil => rfl
  | reject c bad write =>
    simp only [rowsRun, row_send c write.2.1, ite_eq_right bad]
    rw [commit_spec _ _ write, Nat.add_assoc f, balance_step, Nat.add_right_comm]
    unfold test at bad
    rw [history, ite_eq_right bad]
  | pass c good write _ ih =>
    simp only [rowsRun, row_send c write.2.1, ite_eq_left good]
    unfold test at good
    rw [commit_spec _ _ write, Nat.add_assoc f, balance_step, Nat.add_right_comm, ih,
      Nat.add_assoc f (gates W), history, ite_eq_left good]
    rfl

abbrev Output (k L : ℕ) := List (RawHistories.Raw (List Bool) k L) × Running

def tree (W d k L : ℕ) (bs : List Bool) (sites : Fin Q → List Bool) :
    ℕ → List Bool → Output k L → Output k L
  | 0, xs, p =>
    let t := rowsRun W d k bs sites xs (List.finRange L) p.2
    (if t.1 then decode d k L xs :: p.1 else p.1, commit t.2 (leafWords W t.1) 0)
  | n+1, xs, p =>
    let t := tree W d k L bs sites n (false :: xs) p
    tree W d k L bs sites n (true :: xs) t

private theorem leaf_word (W : ℕ) (ok : Bool) : leafWords W ok = encode W (leafDelta ok) := by
  have zero (n : ℕ) : word n 0 = List.replicate n false := by
    induction n <;> simp_all [word, List.replicate_succ]
  funext i
  cases i <;> try rfl
  cases W with
  | zero => rfl
  | succ W => cases ok <;> simp [leafWords, encode, leafDelta, bank, word, zero]

/-- Chronological DFS including branch-to-branch carry of the real bank.
The surcharge is exact on the reached rows; a zero-depth tree writes once. -/
theorem source_tree {depth s a p v t z r u g}
    (st : Stored W d k bs sites (L := L) depth xs s a p v t z r u g) (f : ℕ) :
    tree W d k L bs sites depth xs
        (s.1, encode W (stateBank s a p v), f + balance W s.2 a p) =
      (t.1, encode W (stateBank t z r u), f + g + balance W t.2 z r) := by
  induction st generalizing f with
  | @leaf ys s a p v z r g t ok rows write =>
    simp only [tree, stateBank, source_rows rows, ok, leaf_word]
    rw [commit_spec _ _ write]
    simp only [visit, ok, Nat.add_zero, stateBank]
    rw [Nat.add_right_comm (f+g), Nat.add_assoc f g]
  | branch _ _ left right =>
    rw [tree, left, right, Nat.add_assoc f]

/-- Only integer parameters are supplied. Use the modulus returned by the
streaming search, the first Q binary nodes, and the running data lane itself
for the final addition. No field operations occur in this function. -/
def execute (hq : Q ≤ 2^d) (k L W : ℕ) : Option (Output k L) :=
  let a := setup (send W) d (clear W)
  match a.1 with
  | some (_ :: bs) =>
    let sites := fun i : Fin Q => (alphabet d (Fin.castLE hq i)).val
    let t := tree W d k L bs sites (width d k L) [] ([], fun _ => word W 0, 0)
    let r := ripple (a.2.1.1 .data) (t.2.1 .data) false
    some (t.1.reverse, fun j => if j = Reg.data then r.1 else t.2.1 j,
      t.2.2 + a.2.1.2.cost + a.2.2 + r.2.2)
  | _ => none

def bill (W d extra n : ℕ) := extra + unitCost W * (n + (findBits d).2)

section Extraction
open RawHistories
variable {J : Type} [Field J] [Fintype J] [DecidableEq J] {N : ℕ}

def restore (m : Codec J d) (v : Raw (List Bool) k L) : Raw J k L :=
  fun i j => if h : (v i j).length = d then m.enc.symm ⟨v i j,h⟩ else 0

omit [Fintype J] [DecidableEq J] in
theorem restore_encode (m : Codec J d) (v : Raw J k L) : restore m (m.encode v) = v := by
  funext i j
  unfold restore
  rw [dite_eq_left (show (m.encode v i j).length = d from (m.enc (v i j)).property)]
  exact m.enc.symm_apply_apply _

def scores {Z : Type} [Fintype Z] (f : Z → (Fin N → Bool) → Bool)
    (cuts : List (Finset (Fin N))) : List ℕ :=
  cuts.map fun E => (cuts.map fun D => PairScore.count f D E).sum

def querySlots (Z : Type) [Fintype Z] (cuts : List (Finset (Fin N))) : ℕ :=
  (cuts.map fun E => (cuts.map fun D => Fintype.card (PairScore.Query Z D E)).sum).sum

/-- Semantic consumer interface. The replay bound has `UnusedMap.work`
units. It is not included in the source's Boolean gate count. -/
def Consumed (m : Codec J d) (size : Fintype.card J = 2^d) (nodes : Fin Q ↪ J)
    (fit : Fintype.card J ≤ Fintype.card (Fin N)) (ws : List (Raw (List Bool) k L)) : Prop :=
  let rank := m.rank size
  let vs := (HistoryFilter.generate nodes rank k L).kept
  let states := (ws.map (restore m)).map (UnusedMap.build rank nodes N)
  let cuts := states.map (fun s => s.erased.toFinset)
  cuts = vs.map (rawCut nodes rank fit) ∧
  (states.map (UnusedMap.work Q L)).sum ≤
    2^width d k L * (N + (N+Q)*L + N*L + 2^d*L + 4*(Q*L) + 2*(Q*k*L)) ∧
  ∀ (Z : Type) [Fintype Z] (f : Z → (Fin N → Bool) → Bool),
    scores f cuts = vs.map (HistoryFilter.score nodes rank fit f vs) ∧
    querySlots Z cuts = IteratedErosion.queries nodes rank fit Z k L

theorem consume (m : Codec J d) (size : Fintype.card J = 2^d) (nodes : Fin Q ↪ J)
    (fit : Fintype.card J ≤ Fintype.card (Fin N)) (space : Q*L + Fintype.card J ≤ N)
    (ws : List (Raw (List Bool) k L))
    (out : ws = (HistoryFilter.generate nodes (m.rank size) k L).kept.map m.encode) :
    Consumed m size nodes fit ws := by
  let rank := m.rank size
  let vs := (HistoryFilter.generate nodes rank k L).kept
  have back : ws.map (restore m) = vs := by
    rw [out, List.map_map]
    simp only [Function.comp_def, restore_encode]
    change vs.map id = vs
    simp
  obtain ⟨eq, le, cost⟩ := UnusedMap.emitted_spec rank fit nodes k space
  dsimp only [Consumed]
  rw [back, eq]
  refine ⟨rfl, (le.trans cost).trans_eq ?_, ?_⟩
  · rw [size, ← pow_mul, width, Nat.mul_assoc d]
  intro Z z f
  constructor
  · simp only [scores, List.map_map, Function.comp_def]
    rfl
  · rw [← HistoryFilter.sweepQueries_eq]
    simp only [querySlots, List.map_map, Function.comp_def, HistoryFilter.sweepQueries]
    rfl

end Extraction

/-- A single witness ties the actual output to the stored traversal, the
counter values, ordered cuts, integer scores, and query multiplicity. -/
def Scheduled (hq : Q ≤ 2^d) (k L W G extra n N : ℕ) : Prop :=
  ∃ (J : Type) (_ : Field J) (_ : Fintype J) (_ : DecidableEq J)
    (size : Fintype.card J = 2^d) (m : Codec J d) (nodes : Fin Q ↪ J)
    (fit : Fintype.card J ≤ Fintype.card (Fin N)) (s : State k L) (b : Reads),
    let w := width d k L
    let sites := fun i : Fin Q => (alphabet d (Fin.castLE hq i)).val
    let a := HistoryFilter.generate nodes (m.rank size) k L
    let r := (RowComparisons.generate nodes (m.rank size) k L).2
    let data := (BinaryRadix.canonical hq k L).2
    let final := bank data s.1.length (2^w) r b
    Stored W d k m.bs sites w [] ([], 0) ⟨0,0,0,0,0⟩ Reads.zero 0 s r b (2^w)
      (gates W * (r.rows + 2^w)) ∧
    n = pulses s.2 r b ∧ G = total d data r.rows b s.1.reverse ∧
    extra = gates W * (r.rows + 2^w) + 5*W ∧ Fits W final ∧
    execute hq k L W = some (s.1.reverse, encode W final, bill W d extra n) ∧
    (BinaryRadix.canonical hq k L).1 = some s.1.reverse ∧
    s.1.reverse = a.kept.map m.encode ∧ Consumed m size nodes fit s.1.reverse

theorem routed_source {hq : Q ≤ 2^d} {G extra n N : ℕ}
    (routed : Routed hq k L W G extra n) (space : Q*L + 2^d ≤ N) :
    Scheduled hq k L W G extra n N := by
  obtain ⟨J, _, _, _, size, m, nodes, s, b, st, _, num, fits, small, last, ck, add,
    canon, out, _, gen, fee⟩ := routed
  have room : Q*L + Fintype.card J ≤ N := by rwa [size]
  have fit : Fintype.card J ≤ Fintype.card (Fin N) := by rw [Fintype.card_fin]; omega
  refine ⟨J, inferInstance, inferInstance, inferInstance, size, m, nodes, fit, s, b,
    st, num, gen, fee, ?_, ?_, congrArg Prod.fst canon, out, consume m size nodes fit room _ out⟩
  · intro j
    have old := fits j
    cases j
    · exact last
    all_goals exact old
  let a := (RowComparisons.generate nodes (m.rank size) k L).2
  let w := width d k L
  have start : encode W (stateBank (([],0) : State k L) ⟨0,0,0,0,0⟩ Reads.zero 0) =
      fun _ => word W 0 := by funext i; cases i <;> rfl
  have walk := source_tree st 0
  rw [start, show balance W 0 ⟨0,0,0,0,0⟩ Reads.zero = 0 from rfl, Nat.zero_add,
    Nat.zero_add] at walk
  rw [ck] at add
  have final : ripple (setupWords W (findBits d).2 .data)
      (encode W (stateBank s a b (2^w)) .data) false =
      (word W (BinaryRadix.canonical hq k L).2, false, 5*W) := add
  dsimp only [a, w] at final
  simp only [execute, setup_send small, m.found, walk, final, Option.some.injEq]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext j
    cases j <;> rfl
  · dsimp only [bill]
    rw [fee, num]
    unfold balance unitCost
    ring

open GrowingErosion Filter

theorem eventual_source (C : ℕ) {a : ℝ} (ap : 0 ≤ a) (al : a < 1/2) :
    ∀ᶠ l : ℕ in atTop, ∃ (hq : q l ≤ 2^(l-1)) (G extra n : ℕ),
      let d := l-1
      let w := width d (h l) (steps C a l)
      let W := w + 6*l + 1
      let cost := G + bill W d extra n
      Accounted hq (h l) (steps C a l) G ∧
      Routed hq (h l) (steps C a l) W G extra n ∧
      Scheduled hq (h l) (steps C a l) W G extra n (2^l) ∧
      cost = G + extra + (55*W+187)*(n+(findBits d).2) ∧
      cost ≤ 2^(w+12*l+1) ∧ cost ≤ 2^(removed C a l / 8) ∧
      ∀ N : ℕ, 2^l ≤ N → cost^2 * 2^(N - removed C a l + 1) ≤ 2^(N - target C a l / 4) := by
  filter_upwards [eventual_routing C ap al, eventual_conditions C ap al, eventually_ge_atTop 1,
    overhead 16, (stages_grow C ap al).eventually (eventually_ge_atTop 13)]
    with l run ok large cheap enough
  obtain ⟨hq, G, extra, n, acc, _, routed, _, eq, _, bound, _, _⟩ := run
  let w := width (l-1) (h l) (steps C a l)
  let W := w + 6*l + 1
  have space : removed C a l + M l ≤ 2^l :=
    Nat.add_le_add_right (IteratedErosion.rounded_size (s := target C a l) ok.positive).1 _
      |>.trans ok.space
  have cheap' : 8*(2*l)*(h l+1) ≤ q l := by rw [← Nat.mul_assoc]; exact cheap
  have scale : 8*(2*l*((h l+1)*steps C a l)) ≤ removed C a l := by
    simpa only [removed, Nat.mul_assoc] using Nat.mul_le_mul_right (steps C a l) cheap'
  have room : w + 12*l + 1 ≤ 2*l*((h l+1)*steps C a l) := by
    have t : 13 ≤ (h l+1)*steps C a l := enough.trans (Nat.le_mul_of_pos_left _ (by omega))
    have h₁ := Nat.mul_le_mul_right ((h l+1)*steps C a l) (Nat.sub_le l 1)
    have h₂ := Nat.mul_le_mul_left l t
    unfold w width
    rw [Nat.mul_assoc (l-1), Nat.two_mul, Nat.add_mul l l]
    omega
  have cost : G + bill W (l-1) extra n ≤ 2^(w+12*l+1) := by
    rw [eq] at bound
    rw [pow_succ]
    unfold bill unitCost
    rw [Nat.add_mul]
    have src := Nat.mul_le_mul_right (n+(findBits (l-1)).2)
      (show 88 ≤ rate W by unfold rate; omega)
    change G + extra + rate W * (n+(findBits (l-1)).2) ≤ 2^(w+12*l) at bound
    omega
  refine ⟨hq, G, extra, n, acc, routed, routed_source routed space, ?_, cost,
    cost.trans (Nat.pow_le_pow_right (by decide) (by omega)), ?_⟩
  · unfold bill unitCost rate
    ring
  intro N hn
  have rem : removed C a l ≤ 2^l := (Nat.le_add_right _ _).trans space
  have saving : 2*(2*l*((h l+1)*steps C a l)) + target C a l / 4 + 1 ≤ removed C a l :=
    IteratedErosion.schedule_gap ok.positive ok.scale ok.large cheap'
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left cost 2)).trans
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end LeakyCovers.ErasureSource
