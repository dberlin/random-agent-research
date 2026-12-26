module

public import VisitStorage

@[expose] public section
namespace LeakyCovers.IncrementCost
open BinaryRow BinaryRadix BinaryVisitCost GrowingVisit VisitStorage
open RowComparisons (Result Work)

/-! The events below are a trace semantics, not additional stored lists. Each
source operation signals its own register. The instrumented word arithmetic
counts an OR of carry flags as well as the gates of the adder. Routing, loop
control, addressing and the construction of the setup subtotal are separate. -/

variable {d k L Q W : ℕ} {bs xs : List Bool} {sites : Fin Q → List Bool}

/-- Number of pulses on each wire. Only used to specify the circuit. -/
def hits : List Reg → Bank
  | [] => fun _ => 0
  | i :: es => fun j => hits es j + if i = j then 1 else 0

private theorem hits_append (es fs : List Reg) (j : Reg) :
    hits (es ++ fs) j = hits es j + hits fs j := by
  induction es with
  | nil => simp [hits]
  | cons i es ih => simp only [List.cons_append, hits, ih]; omega

private theorem hits_data (n : ℕ) (j : Reg) :
    hits (List.replicate n Reg.data) j = if Reg.data = j then n else 0 := by
  induction n with
  | zero => simp [hits]
  | succ n ih => simp only [List.replicate_succ, hits, ih]; split <;> omega

def mass (p : Bank) : ℕ :=
  p .data + p .kept + p .visits + p .rows + p .evaluations + p .adds + p .muls +
    p .comparisons + p .requests + p .cells + p .copies

private theorem mass_hits (es : List Reg) : mass (hits es) = es.length := by
  induction es with
  | nil => rfl
  | cons i es ih =>
    rw [List.length_cons, ← ih]
    cases i <;> simp [mass, hits] <;> omega

abbrev Words := Reg → List Bool

def encode (W : ℕ) (p : Bank) : Words := fun i => word W (p i)

/-- A pulse advances one little-endian word by adding zero with carry in.
The Boolean return is the OR of *all* outgoing carries. -/
def tally (W : ℕ) : List Reg → Words → Words × Bool × ℕ
  | [], p => (p, false, 0)
  | i :: es, p =>
    let a := ripple (p i) (word W 0) true
    let r := tally W es (fun j => if i = j then a.1 else p j)
    (r.1, a.2.1 || r.2.1, (a.2.2 + 1) + r.2.2)

private theorem tally_spec (es : List Reg) (p z : Bank) (fit : Fits W z)
    (eq : ∀ j, z j = p j + hits es j) :
    tally W es (encode W p) = (encode W z, false, (5*W+1)*es.length) := by
  induction es generalizing p with
  | nil =>
    have e : z = p := funext fun j => by simpa [hits] using eq j
    simp [tally, e]
  | cons i es ih =>
    let q : Bank := fun j => if i = j then p i + 1 else p j
    have next (j : Reg) : z j = q j + hits es j := by
      simp only [eq, hits, q]
      split
      · subst j; omega
      · omega
    have small := fit i
    simp [eq, hits] at small
    have inc : ripple (word W (p i)) (word W 0) true = (word W (p i+1), false, 5*W) :=
      ripple_word _ _ _ _ (by simp only [Bool.toNat_true, Nat.add_zero]; omega)
    have updated : (fun j => if i = j then word W (p i+1) else encode W p j) = encode W q := by
      funext j
      simp only [encode, q]
      split <;> rfl
    rw [tally, show encode W p i = word W (p i) from rfl, inc]
    simp only [updated, ih q next, Bool.false_or, List.length_cons, Nat.mul_succ]
    rw [Nat.add_comm (5*W+1)]

/- The data-bit events are produced from bit strings, not from the numerical
second projections of the field operations. A pivot bit of one incurs the
actual XOR prefix in addition to the pivot test. -/
open BinaryRemainder

def xorEvents : List Bool → List Bool → List Reg
  | _ :: bs, _ :: xs => .data :: xorEvents bs xs
  | _, _ => []

def productEvents (xs : List Bool) : List Bool → List Reg
  | [] => []
  | false :: ys => .data :: productEvents xs ys
  | true :: ys => .data :: (productEvents xs ys ++ xorEvents xs (BinaryProduct.rows xs ys).1)

def cancelEvents (bs : List Bool) : ℕ → List Bool → List Reg
  | k+1, false :: xs => .data :: cancelEvents bs k xs
  | k+1, true :: xs => .data :: (xorEvents bs xs ++ cancelEvents bs k (xorFront bs xs).1)
  | _, _ => []

def mulEvents (bs xs ys : List Bool) : List Reg :=
  let r := (BinaryProduct.rows xs ys).1
  productEvents xs ys ++ cancelEvents bs (r.length - bs.length) r

private theorem xor_eq (xs ys : List Bool) :
    xorEvents xs ys = List.replicate (xorFront xs ys).2 Reg.data := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih => cases ys <;> simp [xorEvents, xorFront, ih, List.replicate_succ]

private theorem product_eq (xs ys : List Bool) :
    productEvents xs ys = List.replicate (BinaryProduct.rows xs ys).2 Reg.data := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    cases y <;> simp only [productEvents, BinaryProduct.rows, ih, xor_eq, List.replicate_succ]
    rw [List.replicate_add]

private theorem cancel_eq (bs xs : List Bool) (k : ℕ) :
    cancelEvents bs k xs = List.replicate (cancel bs k xs).2 Reg.data := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases x <;> simp only [cancelEvents, cancel, ih, xor_eq, List.replicate_succ]
      rw [Nat.add_comm, List.replicate_add]

private theorem mul_eq (bs xs ys : List Bool) :
    mulEvents bs xs ys = List.replicate (BinaryProduct.mul bs xs ys).2 Reg.data := by
  simp only [mulEvents, BinaryProduct.mul, remainder, product_eq, cancel_eq, List.replicate_add]

/-- A skipped cell is read but not copied. A copied cell drives both wires. -/
def readEvents : List Bool → ℕ → ℕ → List Reg
  | _ :: xs, n+1, d => .cells :: readEvents xs n d
  | _ :: xs, 0, d+1 => .cells :: .copies :: readEvents xs 0 d
  | _, _, _ => []

def fetchEvents (d : ℕ) (xs : List Bool) (i : Fin L) (j : Fin (k+1)) :=
  Reg.requests :: readEvents xs (offset d i j) d

private theorem read_eq {n r c : ℕ} {acc y : List Bool} (a : Read xs n d acc y r c) :
    readWord xs n d acc = y ∧ ∀ j, hits (readEvents xs n d) j =
      bank 0 0 0 ⟨0,0,0,0,0⟩ ⟨0,r,c⟩ j := by
  induction a with
  | done xs acc =>
    constructor
    · cases xs <;> rfl
    · intro j; cases xs <;> cases j <;> rfl
  | skip _ _ ih | copy _ _ ih =>
    refine ⟨ih.1, fun j => ?_⟩
    cases j <;> simp [readEvents, hits, ih.2, bank]

private theorem fetch_eq {i : Fin L} {j : Fin (k+1)} {y b} (a : Fetch d xs i j y b) :
    decode d k L xs i j = y ∧ ∀ z, hits (fetchEvents d xs i j) z =
      bank 0 0 0 ⟨0,0,0,0,0⟩ b z := by
  obtain ⟨val, cost⟩ := read_eq a.2
  refine ⟨val, fun z => ?_⟩
  cases z <;> simp [fetchEvents, hits, cost, bank, a.1]

def evalEvents (d : ℕ) (xs bs x : List Bool) (i : Fin L) :
    (n : ℕ) → (Fin (n+1) → Fin (k+1)) → List Reg
  | 0, js => fetchEvents d xs i (js 0)
  | n+1, js =>
    let tail := fun j : Fin (n+1) => js j.succ
    let v := (horner bs x n (decode d k L xs i ∘ tail)).1
    let p := (BinaryProduct.mul bs v x).1
    evalEvents d xs bs x i n tail ++ (.muls :: mulEvents bs v x) ++
      fetchEvents d xs i (js 0) ++ (.adds :: xorEvents p (decode d k L xs i (js 0)))

private theorem eval_eq {x : List Bool} {i : Fin L} {n a : ℕ}
    {js : Fin (n+1) → Fin (k+1)} {v b} (e : Eval d xs bs x i n js v a b) (j : Reg) :
    hits (evalEvents d xs bs x i n js) j = bank v.2 0 0 ⟨0,0,a,a,0⟩ b j := by
  induction e with
  | constant read => exact (fetch_eq read).2 j
  | step t read ih =>
    obtain ⟨val, cost⟩ := fetch_eq read
    simp only [evalEvents, t.value_eq, val, hits_append, hits, mul_eq, xor_eq, hits_data,
      ih, cost, BinaryProduct.add]
    cases j <;> simp [bank, Reads.add]

def sameEvents : List Bool → List Bool → List Reg
  | x :: xs, y :: ys => .data :: .data :: (if x ^^ y then [] else sameEvents xs ys)
  | _, _ => []

def probeEvents (x : List Bool) : List (List Bool) → List Reg
  | [] => []
  | y :: ys => .comparisons :: (sameEvents x y ++
      if (same x y).1 then [] else probeEvents x ys)

private theorem same_eq (xs ys : List Bool) :
    sameEvents xs ys = List.replicate (same xs ys).2 Reg.data := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      rw [sameEvents, same]
      split <;> simp [ih, List.replicate_succ]

private theorem probe_eq {x ys ok n} (p : Probe x ys ok n) (j : Reg) :
    hits (probeEvents x ys) j = bank (fresh x ys).2 0 0 ⟨0,0,0,0,n⟩ Reads.zero j := by
  induction p with
  | nil => cases j <;> rfl
  | hit eq =>
    cases j <;> simp [probeEvents, eq, fresh, hits, same_eq, hits_data, bank, Reads.zero]
  | miss eq _ ih =>
    simp only [probeEvents, fresh, ite_eq_right eq, hits, hits_append, same_eq, hits_data, ih]
    cases j <;> simp [bank, Reads.zero]
    omega

def scanEvents (d k : ℕ) (bs : List Bool) (sites : Fin Q → List Bool) (xs : List Bool)
    (i : Fin L) : List (Fin Q) → List (List Bool) → List Reg
  | [], _ => []
  | j :: js, seen =>
    let v := (horner bs (sites j) k (decode d k L xs i)).1
    .evaluations :: (evalEvents (k := k) d xs bs (sites j) i k id ++ probeEvents v seen ++
      if (fresh v seen).1 then scanEvents d k bs sites xs i js (v :: seen) else [])

private theorem scan_eq {i : Fin L} {js seen t b}
    (s : Scan d k bs sites xs i js seen t b) (j : Reg) :
    hits (scanEvents d k bs sites xs i js seen) j =
      bank (scan bs sites (decode d k L xs i) js seen).2 0 0
        ⟨0,t.evaluations,t.adds,t.muls,t.comparisons⟩ b j := by
  induction s with
  | nil => cases j <;> rfl
  | stop e p =>
    have eq := e.value_eq
    rw [Function.comp_id] at eq
    simp only [scanEvents, scan, eq, p.ok_eq, Bool.false_eq_true, ↓reduceIte, hits,
      hits_append, eval_eq e, probe_eq p]
    cases j <;> simp [bank, Reads.zero]
  | next e p _ ih =>
    have eq := e.value_eq
    rw [Function.comp_id] at eq
    simp only [scanEvents, scan, eq, p.ok_eq, ite_true, hits, hits_append, eval_eq e,
      probe_eq p, ih]
    cases j <;> simp [bank, Reads.zero, Reads.add] <;> omega

/-- This source does not take a numerical row charge or any work counters. -/
def rowEvents (d k : ℕ) (bs : List Bool) (sites : Fin Q → List Bool) (xs : List Bool)
    (i : Fin L) : List Reg :=
  .rows :: (if Q ≤ 1 then [] else scanEvents d k bs sites xs i (List.finRange Q) [])

private theorem row_eq {i : Fin L} {t b} (c : Check d k bs sites xs i t b) (j : Reg) :
    hits (rowEvents d k bs sites xs i) j = rowDelta (test d k bs sites xs i).2 t b j := by
  unfold Check at c
  unfold rowEvents rowDelta test checkRow
  split
  next e =>
    rw [ite_eq_left e] at c
    rw [c.1, c.2]
    cases j <;> simp [hits, bank, Reads.zero]
  next e =>
    rw [ite_eq_right e] at c
    simp only [hits, scan_eq c]
    cases j <;> simp [bank]

def price (W : ℕ) (p : Bank) := (5*W+1)*mass p

/-- Each row starts from the all-zero bank. The inputs are the traversal
bits and the nodes; the increment appears only in the postcondition. -/
theorem row_spec {i : Fin L} {t b} (c : Check d k bs sites xs i t b)
    (fit : Fits W (rowDelta (test d k bs sites xs i).2 t b)) :
    let inc := rowDelta (test d k bs sites xs i).2 t b
    tally W (rowEvents d k bs sites xs i) (fun _ => word W 0) =
      (encode W inc, false, price W inc) := by
  have eq := funext (row_eq c)
  have spec := tally_spec (rowEvents d k bs sites xs i) (fun _ => 0) _ fit
    (fun j => by rw [Nat.zero_add, row_eq c])
  rw [← mass_hits, eq] at spec
  exact spec

/-- Successful local production at a tested row, before its bank addition. -/
def Built (W d k : ℕ) (bs : List Bool) (sites : Fin Q → List Bool) (xs : List Bool)
    (i : Fin L) (g : ℕ) : Prop :=
  ∃ t b, let inc := rowDelta (test d k bs sites xs i).2 t b
         Check d k bs sites xs i t b ∧ Fits W inc ∧
         tally W (rowEvents d k bs sites xs i) (fun _ => word W 0) = (encode W inc, false, g)

inductive LocalRows (W d k : ℕ) (bs : List Bool) (sites : Fin Q → List Bool) (xs : List Bool) :
    List (Fin L) → ℕ → Prop where
  | nil : LocalRows W d k bs sites xs [] 0
  | reject {i is g} : (test d k bs sites xs i).1 ≠ true → Built W d k bs sites xs i g →
      LocalRows W d k bs sites xs (i :: is) g
  | pass {i is g f} : (test d k bs sites xs i).1 = true → Built W d k bs sites xs i g →
      LocalRows W d k bs sites xs is f → LocalRows W d k bs sites xs (i :: is) (g+f)

/-- Leaf increments need only the final Boolean wire and constants. -/
def leafWords (W : ℕ) (ok : Bool) : Words
  | .kept => (ok :: List.replicate (W-1) false).take W
  | .visits => word W 1
  | _ => word W 0

private theorem leaf_eq (W : ℕ) (ok : Bool) : leafWords W ok = encode W (leafDelta ok) := by
  have zeros (n : ℕ) : word n 0 = List.replicate n false := by
    induction n <;> simp_all [word, List.replicate_succ]
  funext i
  cases i <;> try rfl
  cases W with
  | zero => rfl
  | succ n => cases ok <;> simp [leafWords, encode, leafDelta, bank, word, zeros]

inductive LocalTree (W d k L : ℕ) (bs : List Bool) (sites : Fin Q → List Bool) :
    ℕ → List Bool → ℕ → Prop where
  | leaf {xs g ok} : LocalRows W d k bs sites xs (List.finRange L) g →
      (history bs sites (decode d k L xs) (List.finRange L) 0).1 = ok →
      Fits W (leafDelta ok) → leafWords W ok = encode W (leafDelta ok) →
      LocalTree W d k L bs sites 0 xs g
  | branch {n xs g f} : LocalTree W d k L bs sites n (false :: xs) g →
      LocalTree W d k L bs sites n (true :: xs) f → LocalTree W d k L bs sites (n+1) xs (g+f)

def meter (W x : ℕ) (a : Work) (p : Reads) := price W (bank x 0 0 a p)

private theorem add_meter (W x data : ℕ) (a : Work) (p : Reads) (t : Result) (b : Reads) :
    meter W x a p + price W (rowDelta data t b) = meter W (x+data) (a.charge t) (p.add b) := by
  simp only [meter, price, ← Nat.mul_add, mass, rowDelta, bank, Work.charge, Reads.add]
  congr 1
  omega

private theorem rows_cost {kept visits is x a p y z r fee}
    (s : Rows W d k bs sites xs (L := L) kept visits is x a p y z r fee) :
    ∃ g, LocalRows W d k bs sites xs is g ∧ meter W x a p + g = meter W y z r := by
  induction s with
  | nil => exact ⟨0, .nil, rfl⟩
  | reject row fail write =>
    exact ⟨_, .reject fail ⟨_, _, row, write.2.1, row_spec row write.2.1⟩, add_meter ..⟩
  | pass row ok write _ ih =>
    obtain ⟨f, rest, eq⟩ := ih
    refine ⟨_, .pass ok ⟨_, _, row, write.2.1, row_spec row write.2.1⟩ rest, ?_⟩
    rw [← Nat.add_assoc, add_meter, eq]

private theorem history_ok (w : RawHistories.Raw (List Bool) k L) (is : List (Fin L))
    (x y : ℕ) : (history bs sites w is x).1 = (history bs sites w is y).1 := by
  induction is generalizing x y with
  | nil => rfl
  | cons i is ih => simp only [history]; split <;> [exact ih _ _; rfl]

/-- The telescoping identity charges exactly the rows reached on each branch,
including the one that caused a rejection. No local fit hypothesis is needed. -/
theorem stored_cost {n s a p v t z r u fee}
    (st : Stored W d k bs sites (L := L) n xs s a p v t z r u fee) :
    ∃ g, LocalTree W d k L bs sites n xs g ∧ meter W s.2 a p + g = meter W t.2 z r := by
  induction st with
  | leaf h rows write =>
    obtain ⟨g, row, eq⟩ := rows_cost rows
    subst_vars
    refine ⟨g, .leaf row (history_ok _ _ _ _) write.2.1 (leaf_eq ..), ?_⟩
    exact eq
  | branch _ _ left right =>
    obtain ⟨g, l, le⟩ := left
    obtain ⟨f, r, re⟩ := right
    exact ⟨_, .branch l r, by rw [← Nat.add_assoc, le, re]⟩

/-- Exact local bill on the canonical traversal, with its original setup and
cumulative gate bills and the very same ordered output. -/
def Generated (hq : Q ≤ 2^d) (k L W G extra g : ℕ) : Prop :=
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
    LocalTree W d k L m.bs sites w [] g ∧ g = meter W s.2 r b ∧
    t = (some s.1.reverse, setup + s.2) ∧ s.1.reverse = a.kept.map m.encode ∧
    G = total d t.2 r.rows b s.1.reverse ∧ extra = bill + 5*W

def factor (W Q k : ℕ) := (5*W+1)*(1+Q+Q*k+Q*k+Q.choose 2)

theorem recorded_cost {hq : Q ≤ 2^d} {G extra : ℕ} (st : Recorded hq k L W G extra) :
    ∃ g, Generated hq k L W G extra g ∧ g ≤ factor W Q k * G := by
  obtain ⟨J, _, _, _, size, m, nodes, s, b, _, stored, _, eq, out, _, cost, _, _, _, fee⟩ := st
  let r := (RowComparisons.generate nodes (m.rank size) k L).2
  have valid : r.Valid Q k := (RowComparisons.generate_spec nodes (m.rank size) k L).2.2.2
  obtain ⟨g, tree, id⟩ := stored_cost stored
  have bill : g = meter W s.2 r b := by
    simpa only [show meter W 0 ⟨0,0,0,0,0⟩ Reads.zero = 0 by simp [meter, price, mass, bank,
      Reads.zero], Nat.zero_add] using id
  refine ⟨g, ⟨J, inferInstance, inferInstance, inferInstance, size, m, nodes, s, b,
    stored, tree, bill, eq, out, cost, fee⟩, ?_⟩
  have base : s.2 + (b.cells+b.copies) + b.requests + r.rows ≤ G := by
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
  rw [bill, meter, price, factor, Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  simp only [mass, bank, Nat.add_mul, Nat.one_mul]
  rw [Nat.mul_comm Q G, Nat.mul_comm (Q*k) G, Nat.mul_comm (Q.choose 2) G,
    ← Nat.mul_assoc G Q k]
  omega

open Filter GrowingErosion

private theorem factor_bound {l : ℕ} (large : 5 ≤ l) (len : W ≤ 2^l)
    (nodes : Q ≤ 2^l) (cols : k ≤ 2^l) (pairs : Q.choose 2 ≤ 2^l) :
    1 + factor W Q k ≤ 2^(4*l) := by
  let N := 2^l
  have big : 32 ≤ N := Nat.pow_le_pow_right (by decide : 0 < 2) large
  have sq : N ≤ N*N := Nat.le_mul_of_pos_left _ (by omega)
  have m : Q*k ≤ N*N := Nat.mul_le_mul nodes cols
  have f : 5*W+1 ≤ 6*N := by change W ≤ N at len; omega
  have h : 1+Q+Q*k+Q*k+Q.choose 2 ≤ 5*(N*N) := by
    change Q ≤ N at nodes
    change Q.choose 2 ≤ N at pairs
    omega
  have cube : 1 ≤ N^3 := Nat.one_le_pow _ _ (by omega)
  calc
    _ ≤ 1 + 6*N*(5*(N*N)) := Nat.add_le_add_left (Nat.mul_le_mul f h) _
    _ ≤ 32*N^3 := by nlinarith
    _ ≤ N*N^3 := Nat.mul_le_mul_right _ big
    _ = _ := by rw [← pow_succ', Nat.mul_comm 4, pow_mul]

/-- Local production, cumulative writes and the generation charge together
retain the pair-sweep saving on the growing schedule. -/
theorem eventual_increments (C : ℕ) {a : ℝ} (ap : 0 ≤ a) (al : a < 1/2) :
    ∀ᶠ l : ℕ in atTop, ∃ (hq : q l ≤ 2^(l-1)) (G extra g : ℕ),
      let w := width (l-1) (h l) (steps C a l)
      let W := w + 6*l + 1
      Accounted hq (h l) (steps C a l) G ∧ Recorded hq (h l) (steps C a l) W G extra ∧
      Generated hq (h l) (steps C a l) W G extra g ∧ W ≤ 2^l ∧
      g ≤ factor W (q l) (h l) * G ∧ G + extra + g ≤ 2^(w+12*l) ∧
      G + extra + g ≤ 2^(removed C a l / 8) ∧
      ∀ n : ℕ, 2^l ≤ n → (G + extra + g)^2 * 2^(n - removed C a l + 1) ≤
        2^(n - target C a l / 4) := by
  filter_upwards [eventual_storage C ap al, eventual_conditions C ap al, eventually_ge_atTop 5,
    overhead 16, (stages_grow C ap al).eventually (eventually_ge_atTop 12)]
    with l st ok large cheap enough
  obtain ⟨hq, G, extra, acc, stored, len, _, joint, _, _⟩ := st
  obtain ⟨g, tree, fee⟩ := recorded_cost stored
  let w := width (l-1) (h l) (steps C a l)
  let W := w + 6*l + 1
  have pool : M l ≤ 2^l := Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
  have pairs : (q l).choose 2 ≤ M l := by have := ok.collisions; omega
  have cols : h l + 1 ≤ q l := (Nat.le_mul_of_pos_left _ (by omega : 0 < 16*l)).trans cheap
  have f := factor_bound large len (hq.trans pool) ((Nat.le_succ _).trans (cols.trans
    (hq.trans pool))) (pairs.trans pool)
  have bound : G + extra + g ≤ 2^(w+12*l) := by
    calc
      _ ≤ (1 + factor W (q l) (h l)) * (G + extra) := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_le_add_left (fee.trans (Nat.mul_le_mul_left _ (Nat.le_add_right ..))) _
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
  refine ⟨hq, G, extra, g, acc, stored, tree, len, fee, bound,
    bound.trans (Nat.pow_le_pow_right (by decide) (by omega)), ?_⟩
  intro n hn
  have rem : removed C a l ≤ 2^l := (IteratedErosion.rounded_size (s := target C a l)
    ok.positive).1.trans ((Nat.le_add_right _ _).trans ok.space)
  have saving : 2*(2*l*((h l+1)*steps C a l)) + target C a l / 4 + 1 ≤ removed C a l :=
    IteratedErosion.schedule_gap ok.positive ok.scale ok.large cheap'
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left bound 2)).trans
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)


end LeakyCovers.IncrementCost
