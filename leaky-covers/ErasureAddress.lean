module

public import ErasureSource

@[expose] public section
namespace LeakyCovers.ErasureAddress
open BinaryRadix BinaryVisitCost VisitStorage ErasureSource

/-! `address` takes four little-endian words: coefficient size, column count,
row and column. No stride or offset is an input. As in `RowRouter`, constants
and fanout are wires. The natural numbers returned by these operations are
gate counts only; in particular they never steer the scan. -/

variable {W d k L Q : ℕ} {xs bs : List Bool} {sites : Fin Q → List Bool}

def mask (b : Bool) : List Bool → List Bool × ℕ
  | [] => ([], 0)
  | x :: xs =>
    let r := mask b xs
    ((b && x) :: r.1, r.2 + 1)

private theorem mask_spec (W x : ℕ) (b : Bool) :
    mask b (word W x) = (word W (if b then x else 0), W) := by
  induction W generalizing x with
  | zero => rfl
  | succ W ih => cases b <;> simp [word, mask, ih]

/-- Compute the product with the high digits first, doubling by feeding
the same partial product to both inputs of a ripple adder. -/
def times (xs : List Bool) : List Bool → List Bool × ℕ
  | [] => (word xs.length 0, 0)
  | b :: ys =>
    let t := times xs ys
    let p := ripple t.1 t.1 false
    let a := mask b xs
    let z := ripple p.1 a.1 false
    (z.1, t.2 + p.2.2 + a.2 + z.2.2)

private theorem plus_spec {x y : ℕ} (fit : x+y < 2^W) :
    ripple (word W x) (word W y) false = (word W (x+y), false, 5*W) :=
  ripple_word W x y false fit

private theorem times_aux (x y n : ℕ) (small : x*y < 2^n) (fit : x*y < 2^W) :
    times (word W x) (word n y) = (word W (x*y), 11*W*n) := by
  induction n generalizing y with
  | zero =>
    rw [pow_zero] at small
    rw [word, times, word_length, show x*y = 0 by omega, Nat.mul_zero]
  | succ n ih =>
    let u := x * (y/2)
    have e : u + u + (if decide (y%2 = 1) then x else 0) = x*y := by
      have h := congrArg (x * ·) (Nat.mod_add_div y 2)
      rw [Nat.mul_add, Nat.two_mul, Nat.mul_add] at h
      by_cases odd : y%2 = 1
      · simp only [odd, Nat.mul_one, decide_true, ite_true] at h ⊢
        exact (Nat.add_comm _ _).trans h
      · simp only [show y%2 = 0 by omega, Nat.mul_zero, Nat.zero_add] at h
        simpa only [decide_eq_false odd, Bool.false_eq_true, ite_false, Nat.add_zero] using h
    rw [pow_succ] at small
    have next : times (word W x) (word n (y/2)) = (word W u, 11*W*n) :=
      ih _ (by change u < _; omega) (by change u < _; omega)
    rw [word, times, next, mask_spec]
    simp only [plus_spec (show u + u < 2^W by omega), plus_spec (e.trans_lt fit), e]
    congr 1
    ring

/-- A bound on the product alone suffices, even when an input is zero
and the other is too large for the register. Neither addition wraps. -/
theorem times_spec {x y : ℕ} (fit : x*y < 2^W) :
    times (word W x) (word W y) = (word W (x*y), 11*W*W) :=
  times_aux _ _ _ fit fit

def address (size cols row col : List Bool) : List Bool × ℕ :=
  let stride := times size cols
  let base := times stride.1 row
  let step := times size col
  let z := ripple base.1 step.1 false
  (z.1, stride.2 + base.2 + step.2 + z.2.2)

private theorem bounds (d : ℕ) (i : Fin L) (j : Fin (k+1)) :
    d*(k+1) ≤ width d k L ∧ offset d i j + d ≤ width d k L := by
  have hi := Nat.mul_le_mul_left (d * (k+1)) i.isLt
  have hj := Nat.mul_le_mul_left d j.isLt
  rw [Nat.mul_succ] at hi hj
  exact ⟨Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt i.isLt), by unfold offset width; omega⟩

theorem address_spec (fit : width d k L < 2^W) (i : Fin L) (j : Fin (k+1)) :
    address (word W d) (word W (k+1)) (word W i.val) (word W j.val) =
      (word W (offset d i j), 33*W^2 + 5*W) := by
  obtain ⟨stride, bound⟩ := bounds d i j
  have last : d*(k+1)*i.val + d*j.val < 2^W :=
    (Nat.le_add_right _ d).trans_lt (bound.trans_lt fit)
  simp only [address, times_spec (stride.trans_lt fit),
    times_spec ((Nat.le_add_right ..).trans_lt last),
    times_spec ((Nat.le_add_left ..).trans_lt last), plus_spec last, offset]
  congr 1
  ring

/-- Subtract the incoming borrow. XOR writes the difference, NOT and AND
propagate the borrow. A final borrow is the zero test when `c = true`. -/
def down : List Bool → Bool → List Bool × Bool × ℕ
  | [], c => ([], c, 0)
  | x :: xs, c =>
    let t := down xs (!x && c)
    ((x ^^ c) :: t.1, t.2.1, t.2.2 + 3)

private theorem idle (xs : List Bool) : down xs false = (xs, false, 3*xs.length) := by
  induction xs <;> simp_all [down, Nat.mul_succ]

private theorem empty (W : ℕ) :
    down (word W 0) true = (List.replicate W true, true, 3*W) := by
  induction W <;> simp_all [down, word, List.replicate_succ, Nat.mul_succ]

theorem down_succ {n : ℕ} (fit : n+1 < 2^W) :
    down (word W (n+1)) true = (word W n, false, 3*W) := by
  induction W generalizing n with
  | zero => rw [pow_zero] at fit; omega
  | succ W ih =>
    rw [pow_succ] at fit
    by_cases e : n%2 = 1
    · simp only [word, e, show (n+1)%2 = 0 by omega, show (n+1)/2 = n/2+1 by omega,
        down, Nat.mul_succ]
      exact congrArg (fun t : List Bool × Bool × ℕ => (true :: t.1, t.2.1, t.2.2+3))
        (ih (n := n/2) (by omega))
    · simp [word, down, e, show (n+1)%2 = 1 by omega, show (n+1)/2 = n/2 by omega,
        idle, word_length, Nat.mul_succ]

section Stream
variable {α : Type} (emit : α → Reg → α)

/-- Each phase tries one decrement per consumed cell and one final
decrement. At end of tape it discards the trial, even on short inputs. -/
def copyBits : List Bool → List Bool → List Bool → α → (List Bool × α) × ℕ
  | [], r, acc, s => ((acc,s), (down r true).2.2)
  | b :: us, r, acc, s =>
    let t := down r true
    if t.2.1 then ((acc,s), t.2.2) else
      let z := copyBits us t.1 (b :: acc) (emit (emit s .cells) .copies)
      (z.1, t.2.2 + z.2)

def seekBits : List Bool → List Bool → List Bool → α → (List Bool × α) × ℕ
  | [], n, r, s =>
    let z := copyBits emit [] r [] s
    (z.1, (down n true).2.2 + z.2)
  | b :: us, n, r, s =>
    let t := down n true
    let z := if t.2.1 then copyBits emit (b :: us) r [] s
             else seekBits us t.1 r (emit s .cells)
    (z.1, t.2.2 + z.2)

def readBits (xs size cols row col : List Bool) (s : α) : (List Bool × α) × ℕ :=
  let a := address size cols row col
  let t := seekBits emit xs a.1 size (emit s .requests)
  (t.1, a.2 + t.2)

private theorem down_cost (us : List Bool) (c : Bool) :
    (down us c).2.2 = 3*us.length := by
  induction us generalizing c with
  | nil => rfl
  | cons b us ih => simp only [down, ih, List.length_cons, Nat.mul_succ]

private theorem copy_spec (xs acc : List Bool) (s : α) (hd : d < 2^W) :
    copyBits emit xs (word W d) acc s =
      (load emit xs 0 d acc s, 3*W*(min xs.length d + 1)) := by
  induction xs generalizing acc s d with
  | nil => simp [copyBits, down_cost, word_length, load]
  | cons b us ih =>
    cases d with
    | zero => simp [copyBits, empty, load]
    | succ d =>
      simp only [copyBits, down_succ hd, Bool.false_eq_true, ite_false, load,
        ih _ _ (show d < 2^W by omega), List.length_cons, Nat.succ_min_succ]
      rw [Nat.succ_eq_add_one]
      congr 1
      ring

private theorem seek_spec (xs : List Bool) {n : ℕ} (s : α) (hn : n < 2^W) (hd : d < 2^W) :
    seekBits emit xs (word W n) (word W d) s =
      (load emit xs n d [] s, 3*W*(min xs.length (n+d) + 2)) := by
  induction xs generalizing n s with
  | nil =>
    simp [seekBits, copyBits, down_cost, word_length, load, Nat.mul_two]
  | cons b us ih =>
    cases n with
    | zero =>
      simp only [seekBits, empty, ite_true, copy_spec emit _ _ _ hd, Nat.zero_add]
      congr 1
      ring
    | succ n =>
      simp only [seekBits, down_succ hn, Bool.false_eq_true, ite_false, load,
        ih _ (show n < 2^W by omega), List.length_cons, Nat.succ_add, Nat.succ_min_succ]
      simp only [Nat.succ_eq_add_one]
      congr 1
      ring

/-- Exact source behavior for arbitrary sinks and even short inputs. No
conversion back to a natural number occurs between `address` and the scan. -/
theorem readBits_spec (fit : width d k L < 2^W) (xs : List Bool)
    (i : Fin L) (j : Fin (k+1)) (s : α) :
    readBits emit xs (word W d) (word W (k+1)) (word W i.val) (word W j.val) s =
      (fetch emit d xs i j s,
        33*W^2 + 5*W + 3*W*(min xs.length (offset d i j + d) + 2)) := by
  have small := (bounds d i j).2.trans_lt fit
  simp only [readBits, address_spec fit, seek_spec emit _ _ ((Nat.le_add_right ..).trans_lt small)
    ((Nat.le_add_left ..).trans_lt small), fetch]

/-- The address port at the input of a valid tape, with an automatically
sufficient width. The first projection is the actual reversed slice. -/
theorem coefficient (len : xs.length = width d k L) (i : Fin L) (j : Fin (k+1)) (s : α) :
    let w := width d k L
    let A := w.log2 + 1
    let z := readBits emit xs (word A d) (word A (k+1)) (word A i.val) (word A j.val) s
    z.1 = fetch emit d xs i j s ∧
    z.1.1 = readWord xs (offset d i j) d [] ∧
    z.1.1 = ((xs.drop (offset d i j)).take d).reverse ∧
    Read xs (offset d i j) d [] z.1.1 (offset d i j + d) d ∧
    z.2 ≤ 33*A^2 + 5*A + 3*A*(w+2) := by
  have fit : width d k L < 2^((width d k L).log2 + 1) := Nat.lt_log2_self
  have bound := (bounds d i j).2
  have src : (fetch emit d xs i j s).1 = readWord xs (offset d i j) d [] :=
    congrArg Prod.fst (source_eval emit d xs [] [] i 0 (fun _ => j) s)
  have spec := readWord_spec xs (offset d i j) d [] (by omega)
  simp only [readBits_spec emit fit, src, len, min_eq_right bound, true_and]
  exact ⟨by simpa only [List.append_nil] using spec.1, spec.2,
    Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right bound 2)) _⟩

/-- One address and two terminating trials per request; one successful
decrement per cell, including every skipped cell. -/
def fee (A : ℕ) (b : Reads) := (33*A^2 + 11*A)*b.requests + 3*A*b.cells

private theorem fee_add (A : ℕ) (u v : Reads) : fee A (u.add v) = fee A u + fee A v := by
  unfold fee Reads.add
  dsimp only
  ring

variable {A : ℕ}

private theorem read_size {n r c : ℕ} {acc y : List Bool} (a : Read xs n d acc y r c) :
    r = n+d ∧ n+d ≤ xs.length := by
  induction a with
  | done => exact ⟨rfl, Nat.zero_le _⟩
  | skip _ _ ih | copy _ _ ih => rw [List.length_cons]; constructor <;> omega

private theorem request_spec {i : Fin L} {j : Fin (k+1)} {y b}
    (fit : width d k L < 2^A) (f : Fetch d xs i j y b) (s : α) :
    readBits emit xs (word A d) (word A (k+1)) (word A i.val) (word A j.val) s =
      (fetch emit d xs i j s, fee A b) := by
  obtain ⟨size, bound⟩ := read_size f.2
  rw [readBits_spec emit fit, min_eq_right bound, fee, f.1, size]
  congr 1
  ring

/-- `row` and `js` are the input words for the row and successive column
indices, not the addresses of their coefficients. -/
def evalBits (size cols row xs bs x : List Bool) :
    (n : ℕ) → (Fin (n+1) → List Bool) → α → (List Bool × α) × ℕ
  | 0, js, s => readBits emit xs size cols row (js 0) s
  | n+1, js, s =>
    let t := evalBits size cols row xs bs x n (fun j => js j.succ) s
    let p := multiply emit bs t.1.1 x (emit t.1.2 .muls)
    let a := readBits emit xs size cols row (js 0) p.2
    (xorRun emit p.1 a.1.1 (emit a.1.2 .adds), t.2 + a.2)

theorem eval_spec {x : List Bool} {i : Fin L} {n a : ℕ} {js : Fin (n+1) → Fin (k+1)} {v b}
    (fit : width d k L < 2^A) (e : Eval d xs bs x i n js v a b) (s : α) :
    evalBits emit (word A d) (word A (k+1)) (word A i.val) xs bs x n
      (fun j => word A (js j).val) s = (evaluate emit d xs bs x i n js s, fee A b) := by
  induction e with
  | constant f => exact request_spec emit fit f s
  | step _ f ih => simp only [evalBits, ih, request_spec emit fit f, evaluate, fee_add]

def scanBits (size cols row : List Bool) (A k : ℕ) (bs : List Bool)
    (sites : Fin Q → List Bool) (xs : List Bool) :
    List (Fin Q) → List (List Bool) → α → (Bool × α) × ℕ
  | [], _, s => ((true,s), 0)
  | j :: js, seen, s =>
    let v := evalBits emit size cols row xs bs (sites j) k
      (fun h => word A h.val) (emit s .evaluations)
    let t := probeRun emit v.1.1 seen v.1.2
    if t.1 then
      let z := scanBits size cols row A k bs sites xs js (v.1.1 :: seen) t.2
      (z.1, z.2 + v.2)
    else ((false, t.2), v.2)

def rowBits (A d k : ℕ) (bs : List Bool) (sites : Fin Q → List Bool) (xs : List Bool)
    (i : Fin L) (s : α) :=
  let t := emit s .rows
  if Q ≤ 1 then ((true,t), 0)
  else scanBits emit (word A d) (word A (k+1)) (word A i.val) A k bs sites xs
    (List.finRange Q) [] t

open BinaryRow

private theorem compare_value (us vs : List Bool) (s : α) :
    (compareRun emit us vs s).1 = (same us vs).1 := by
  induction us generalizing vs s with
  | nil => cases vs <;> rfl
  | cons b us ih =>
    cases vs with
    | nil => rfl
    | cons c vs => simp only [compareRun, same]; split <;> simp [ih]

private theorem probe_value (x : List Bool) (ys : List (List Bool)) (s : α) :
    (probeRun emit x ys s).1 = (fresh x ys).1 := by
  induction ys generalizing s with
  | nil => rfl
  | cons y ys ih =>
    simp only [probeRun, fresh, compare_value]
    split <;> simp [ih]

private theorem eval_value {x : List Bool} {i : Fin L} {v a b}
    (e : Eval (h := k) d xs bs x i k id v a b) (s : α) :
    (evaluate (k := k) emit d xs bs x i k id s).1 = v.1 := by
  rw [source_eval, e.value_eq]

private theorem scan_spec {i : Fin L} {js seen t b}
    (fit : width d k L < 2^A) (c : Scan d k bs sites xs i js seen t b) (s : α) :
    scanBits emit (word A d) (word A (k+1)) (word A i.val) A k bs sites xs js seen s =
      (scanRun emit d k bs sites xs i js seen s, fee A b) := by
  induction c generalizing s with
  | nil => simp [scanBits, scanRun, fee, Reads.zero]
  | stop e p =>
    have h := eval_spec emit fit e (emit s .evaluations)
    simp only [id_eq] at h
    simp only [scanBits, scanRun, h, eval_value emit e, probe_value,
      p.ok_eq, Bool.false_eq_true, ite_false]
  | next e p _ ih =>
    have h := eval_spec emit fit e (emit s .evaluations)
    simp only [id_eq] at h
    simp only [scanBits, scanRun, h, eval_value emit e, probe_value,
      p.ok_eq, ite_true, ih, fee_add]

/-- Includes the terminating collision and the zero-evaluation branch. -/
theorem row_spec {i : Fin L} {t b} (fit : width d k L < 2^A)
    (c : Check d k bs sites xs i t b) (s : α) :
    rowBits emit A d k bs sites xs i s = (rowRun emit d k bs sites xs i s, fee A b) := by
  unfold Check at c
  unfold rowBits rowRun
  split
  next h => rw [ite_eq_left h] at c; simp [c.2, fee, Reads.zero]
  next h => rw [ite_eq_right h] at c; exact scan_spec emit fit c _
end Stream

open IncrementCost RowRouter BinaryRow
variable {A : ℕ}

/-- Charge separately from the router and bank bill. The extra accumulator
is instrumentation, never an input to the machine's decisions. -/
def rowsBits (A W d k : ℕ) (bs : List Bool) (sites : Fin Q → List Bool) (xs : List Bool) :
    List (Fin L) → Running → ℕ → (Bool × Running) × ℕ
  | [], p, g => ((true,p),g)
  | i :: is, p, g =>
    let t := rowBits (send W) A d k bs sites xs i (clear W)
    let r := commit p t.1.2.1.1 (t.1.2.1.2.cost + t.1.2.2)
    if t.1.1 then rowsBits A W d k bs sites xs is r (g+t.2)
    else ((false,r), g+t.2)

theorem rows_spec {kept visits is x a p y z r g}
    (fit : width d k L < 2^A) (st : Rows W d k bs sites xs (L := L) kept visits is x a p y z r g)
    (q : Running) :
    rowsBits A W d k bs sites xs is q (fee A p) = (rowsRun W d k bs sites xs is q, fee A r) := by
  induction st generalizing q with
  | nil => rfl
  | reject c bad write =>
    simp only [rowsBits, rowsRun, row_spec (send W) fit c, row_send c write.2.1,
      ite_eq_right bad, fee_add]
  | pass c good write _ ih =>
    simp only [rowsBits, rowsRun, row_spec (send W) fit c, row_send c write.2.1,
      ite_eq_left good, fee_add, ← ih]

def treeBits (A W d k L : ℕ) (bs : List Bool) (sites : Fin Q → List Bool) :
    ℕ → List Bool → Output k L → ℕ → Output k L × ℕ
  | 0, xs, p, g =>
    let t := rowsBits A W d k bs sites xs (List.finRange L) p.2 g
    ((if t.1.1 then decode d k L xs :: p.1 else p.1, commit t.1.2 (leafWords W t.1.1) 0), t.2)
  | n+1, xs, p, g =>
    let t := treeBits A W d k L bs sites n (false :: xs) p g
    treeBits A W d k L bs sites n (true :: xs) t.1 t.2

/-- The entire traversal has the same output and router bill; the extra
gate count telescopes on the original read bank, even on rejected rows.
This covers coefficient fetches *during filtering*, not later use of the
retained views. The code still takes index words from the loop schedule;
control and index generation, memory movement and storage, site lookup,
and replay/scoring are not charged as Boolean circuits here. -/
theorem tree_spec {depth s a p v t z r u g}
    (fit : width d k L < 2^A)
    (st : Stored W d k bs sites (L := L) depth xs s a p v t z r u g) (q : Output k L) :
    treeBits A W d k L bs sites depth xs q (fee A p) =
      (tree W d k L bs sites depth xs q, fee A r) := by
  induction st generalizing q with
  | leaf _ rows _ => simp only [treeBits, tree, rows_spec fit rows]
  | branch _ _ left right => simp only [treeBits, tree, left, right]

open GrowingVisit BinaryRemainder

def executeBits (hq : Q ≤ 2^d) (k L A W : ℕ) : Option (Output k L × ℕ) :=
  let a := setup (send W) d (clear W)
  match a.1 with
  | some (_ :: bs) =>
    let sites := fun i : Fin Q => (alphabet d (Fin.castLE hq i)).val
    let t := treeBits A W d k L bs sites (width d k L) [] ([], fun _ => word W 0, 0) 0
    let r := ripple (a.2.1.1 .data) (t.1.2.1 .data) false
    some ((t.1.1.reverse, fun j => if j = Reg.data then r.1 else t.1.2.1 j,
      t.1.2.2 + a.2.1.2.cost + a.2.2 + r.2.2), t.2)
  | _ => none

/-- Both executions agree on the full output, including the bank. The
additional gate count is identified by the bank's actual binary words. -/
def Addressed (hq : Q ≤ 2^d) (k L A W G extra n f : ℕ) : Prop :=
  ∃ o : Output k L, execute hq k L W = some o ∧ executeBits hq k L A W = some (o,f) ∧
    o.2.2 = bill W d extra n ∧
    f = (33*A^2 + 11*A)*value (o.2.1 .requests) + 3*A*value (o.2.1 .cells) ∧
    f ≤ (33*A^2 + 11*A)*G

theorem scheduled_address {hq : Q ≤ 2^d} {G extra n N : ℕ}
    (fit : width d k L < 2^A) (r : Scheduled hq k L W G extra n N) :
    ∃ f, Addressed hq k L A W G extra n f := by
  obtain ⟨J, _, _, _, size, m, nodes, _, s, b, stored, _, gen, _, fits, run, _⟩ := r
  let a := (RowComparisons.generate nodes (m.rank size) k L).2
  let p := bank (BinaryRadix.canonical hq k L).2 s.1.length (2^(width d k L)) a b
  refine ⟨fee A b, (s.1.reverse, encode W p, bill W d extra n), run, ?_, rfl, ?_, ?_⟩
  · have fold := tree_spec fit stored ([], fun _ => word W 0, 0)
    have eq : executeBits hq k L A W = (execute hq k L W).map (fun o => (o, fee A b)) := by
      rw [show fee A Reads.zero = 0 from rfl] at fold
      simp only [executeBits, execute, source_setup, m.found, fold, Option.map_some]
    rw [eq, run]
    rfl
  · have req : b.requests < 2^W := fits .requests
    have cells : b.cells < 2^W := fits .cells
    simp only [encode, p, bank, fee, value_word req, value_word cells]
  · have counts : b.requests + b.cells ≤ G := by
      have leaves : 0 < 2^width d k L := Nat.pow_pos (by decide)
      rw [gen]
      unfold total
      dsimp only
      omega
    apply le_trans _ (Nat.mul_le_mul_left _ counts)
    rw [fee, Nat.mul_add]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _

open Filter GrowingErosion

private theorem factor_bound {l : ℕ} (large : 10 ≤ l) (len : W ≤ 2^l)
    (nodes : Q ≤ 2^l) (cols : k ≤ 2^l) (pairs : Q.choose 2 ≤ 2^l) :
    1 + unitCost W * eventFactor Q k + (33*l^2 + 11*l) ≤ 2^(4*l) := by
  let N := 2^l
  have big : 1024 ≤ N := Nat.pow_le_pow_right (by decide : 0 < 2) large
  have sq : N ≤ N*N := Nat.le_mul_of_pos_left _ (by omega)
  have m : Q*k ≤ N*N := Nat.mul_le_mul nodes cols
  have f : unitCost W ≤ 56*N := by unfold unitCost rate; change W ≤ N at len; omega
  have e : eventFactor Q k ≤ 5*(N*N) := by
    unfold eventFactor
    change Q ≤ N at nodes
    change Q.choose 2 ≤ N at pairs
    omega
  have cube : N*N ≤ N^3 := by
    rw [pow_succ, pow_two]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have lin : l ≤ N := Nat.lt_two_pow_self.le
  have quad : l^2 ≤ N*N := by rw [pow_two]; exact Nat.mul_le_mul lin lin
  calc
    _ ≤ 1 + 56*N*(5*(N*N)) + (33*(N*N) + 11*N) := by
      exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul f e) _)
        (Nat.add_le_add (Nat.mul_le_mul_left _ quad) (Nat.mul_le_mul_left _ lin))
    _ ≤ 1024*N^3 := by nlinarith
    _ ≤ N*N^3 := Nat.mul_le_mul_right _ big
    _ = _ := by rw [← pow_succ', Nat.mul_comm 4, pow_mul]

/-- The filtering addresses need only `l` bits, not the full bank width.
Their additional gates fit the original `w + 12*l` exponent. -/
theorem eventual_address (C : ℕ) {a : ℝ} (ap : 0 ≤ a) (al : a < 1/2) :
    ∀ᶠ l : ℕ in atTop, ∃ (hq : q l ≤ 2^(l-1)) (G extra n f : ℕ),
      let d := l-1
      let w := width d (h l) (steps C a l)
      let W := w + 6*l + 1
      let cost := G + bill W d extra n + f
      Accounted hq (h l) (steps C a l) G ∧
      Scheduled hq (h l) (steps C a l) W G extra n (2^l) ∧
      Addressed hq (h l) (steps C a l) l W G extra n f ∧
      w < 2^l ∧ cost ≤ 2^(w+12*l) ∧ cost ≤ 2^(removed C a l / 8) ∧
      ∀ N : ℕ, 2^l ≤ N → cost^2 * 2^(N - removed C a l + 1) ≤ 2^(N - target C a l / 4) := by
  filter_upwards [eventual_storage C ap al, eventual_conditions C ap al, eventually_ge_atTop 10,
    overhead 16, (stages_grow C ap al).eventually (eventually_ge_atTop 12)]
    with l st ok large cheap enough
  obtain ⟨hq, G, extra, acc, stored, len, _, joint, _, _⟩ := st
  obtain ⟨n, routed, _, pulsesBound⟩ := recorded_routing stored
  let w := width (l-1) (h l) (steps C a l)
  let W := w + 6*l + 1
  have fits : w < 2^l := by change W ≤ 2^l at len; unfold W at len; omega
  have space : removed C a l + M l ≤ 2^l :=
    Nat.add_le_add_right (IteratedErosion.rounded_size (s := target C a l) ok.positive).1 _
      |>.trans ok.space
  have sched := routed_source routed space
  obtain ⟨f, addressed⟩ := scheduled_address fits sched
  have add : f ≤ (33*l^2 + 11*l)*G := by
    obtain ⟨_, _, _, _, _, b⟩ := addressed
    exact b
  have pool : M l ≤ 2^l := by omega
  have pairs : (q l).choose 2 ≤ M l := by have := ok.collisions; omega
  have cols : h l + 1 ≤ q l := (Nat.le_mul_of_pos_left _ (by omega : 0 < 16*l)).trans cheap
  have factor := factor_bound large len (hq.trans pool) ((Nat.le_succ _).trans (cols.trans
    (hq.trans pool))) (pairs.trans pool)
  have bound : G + bill W (l-1) extra n + f ≤ 2^(w+12*l) := by
    calc
      _ ≤ (1 + unitCost W * eventFactor (q l) (h l) + (33*l^2 + 11*l)) * (G + extra) := by
        rw [bill, ← Nat.add_assoc G, Nat.add_mul, Nat.add_mul, Nat.one_mul,
          Nat.mul_assoc (unitCost W)]
        exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ (pulsesBound.trans
          (Nat.mul_le_mul_left _ (Nat.le_add_right ..)))) _)
          (add.trans (Nat.mul_le_mul_left _ (Nat.le_add_right ..)))
      _ ≤ 2^(4*l) * 2^(w+8*l) := Nat.mul_le_mul factor joint
      _ = _ := by rw [← pow_add]; congr 1; omega
  have cheap' : 8*(2*l)*(h l+1) ≤ q l := by rw [← Nat.mul_assoc]; exact cheap
  have scale : 8*(2*l*((h l+1)*steps C a l)) ≤ removed C a l := by
    simpa only [removed, Nat.mul_assoc] using Nat.mul_le_mul_right (steps C a l) cheap'
  have room : w + 12*l ≤ 2*l*((h l+1)*steps C a l) := by
    have twelve : 12 ≤ (h l+1)*steps C a l := enough.trans (Nat.le_mul_of_pos_left _ (by omega))
    unfold w width
    rw [Nat.mul_assoc (l-1), Nat.mul_comm 12, Nat.mul_assoc 2, Nat.two_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.sub_le ..)) (Nat.mul_le_mul_left _ twelve)
  refine ⟨hq, G, extra, n, f, acc, sched, addressed, fits, bound,
    bound.trans (Nat.pow_le_pow_right (by decide) (by omega)), ?_⟩
  intro N hn
  have saving : 2*(2*l*((h l+1)*steps C a l)) + target C a l / 4 + 1 ≤ removed C a l :=
    IteratedErosion.schedule_gap ok.positive ok.scale ok.large cheap'
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left bound 2)).trans
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

example : (address (word 4 2) (word 4 3) (word 4 1) (word 4 2)).1 = word 4 10 := by decide
example : (readBits (fun s r => r :: s) [true,false,true] (word 3 2) (word 3 2)
    (word 3 0) (word 3 1) []).1 = ([true], [Reg.copies,.cells,.cells,.cells,.requests]) := by decide
example : readBits (fun s r => r :: s) [] [] [] [] [] [] = (([], [Reg.requests]), 0) := by decide

end LeakyCovers.ErasureAddress
