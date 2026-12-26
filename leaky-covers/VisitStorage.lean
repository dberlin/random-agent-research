module

public import GrowingVisit

@[expose] public section
namespace LeakyCovers.VisitStorage
open BinaryRow BinaryRadix BinaryVisitCost GrowingVisit
open RowComparisons (Result Work)

/-! Counter storage for the growing menu. `State` carries the actual binary
filter charge and the list of retained views. We also store its length, the
number of leaves, and the `Work` and `Reads` statistics, even though those
statistics are proof-only in the original implementation. The derivations
below do not store a trace. They charge Boolean gates for adding the supplied
row totals to the running registers, not for producing those totals. -/

/-- Fixed-width little-endian encoding; `word` is a specification, not a
conversion required between additions. -/
def word : ℕ → ℕ → List Bool
  | 0, _ => []
  | W+1, x => decide (x % 2 = 1) :: word W (x / 2)

theorem word_length (W x : ℕ) : (word W x).length = W := by
  induction W generalizing x <;> simp_all [word]

def cell (x y c : Bool) : Bool × Bool :=
  let p := x ^^ y
  (p ^^ c, (x && y) || (p && c))

/-- Two XORs, two ANDs and one OR per bit. Return the carry out as well. -/
def ripple : List Bool → List Bool → Bool → List Bool × Bool × ℕ
  | x :: xs, y :: ys, c =>
    let a := cell x y c
    let r := ripple xs ys a.2
    (a.1 :: r.1, r.2.1, 5 + r.2.2)
  | _, _, c => ([], c, 0)

private theorem cell_value : ∀ x y c : Bool,
    (cell x y c).1.toNat + 2 * (cell x y c).2.toNat = x.toNat + y.toNat + c.toNat := by
  decide

private theorem low (n : ℕ) : (decide (n % 2 = 1)).toNat = n % 2 := by
  by_cases e : n % 2 = 1
  · simp [e]
  · simp [show n % 2 = 0 by omega]

def value : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * value bs

theorem value_word {W x : ℕ} (fits : x < 2^W) : value (word W x) = x := by
  induction W generalizing x with
  | zero => simp only [pow_zero] at fits; rw [word, value]; omega
  | succ W ih =>
    rw [pow_succ] at fits
    rw [word, value, low, ih (by omega)]
    omega

/-- A zero final carry, not merely a congruence modulo the register size. -/
theorem ripple_word (W x y : ℕ) (c : Bool) (fit : x + y + c.toNat < 2^W) :
    ripple (word W x) (word W y) c = (word W (x + y + c.toNat), false, 5*W) := by
  induction W generalizing x y c with
  | zero =>
    cases c <;> simp [ripple, word] at fit ⊢
  | succ W ih =>
    let a := cell (decide (x % 2 = 1)) (decide (y % 2 = 1)) c
    have e : a.1.toNat + 2*a.2.toNat = x%2 + y%2 + c.toNat := by
      rw [← low x, ← low y]; exact cell_value _ _ _
    have digit : a.1 = decide ((x+y+c.toNat)%2 = 1) := by
      have bit : a.1.toNat ≤ 1 := by cases a.1 <;> decide
      rw [Bool.eq_iff_iff, decide_eq_true_eq, ← Bool.toNat_eq_one]
      omega
    have half : x/2 + y/2 + a.2.toNat = (x+y+c.toNat)/2 := by
      have bit : a.1.toNat ≤ 1 := by cases a.1 <;> decide
      omega
    rw [pow_succ] at fit
    rw [word, word, ripple]
    rw [ih (x/2) (y/2) a.2 (by omega), half, word, ← digit, Nat.mul_succ, Nat.add_comm 5]

inductive Reg where
  | data | kept | visits | rows | evaluations | adds | muls | comparisons | requests | cells | copies
  deriving DecidableEq

instance : Fintype Reg where
  elems := {.data, .kept, .visits, .rows, .evaluations, .adds, .muls, .comparisons,
    .requests, .cells, .copies}
  complete i := by cases i <;> simp

abbrev Bank := Reg → ℕ

def bank (data kept visits : ℕ) (a : Work) (b : Reads) : Bank
  | .data => data
  | .kept => kept
  | .visits => visits
  | .rows => a.rows
  | .evaluations => a.evaluations
  | .adds => a.adds
  | .muls => a.muls
  | .comparisons => a.comparisons
  | .requests => b.requests
  | .cells => b.cells
  | .copies => b.copies

def Fits (W : ℕ) (p : Bank) : Prop := ∀ i, p i < 2^W

def Writes (W : ℕ) (p inc z : Bank) : Prop :=
  Fits W p ∧ Fits W inc ∧ Fits W z ∧ ∀ i,
    ripple (word W (p i)) (word W (inc i)) false = (word W (z i), false, 5*W)

def gates (W : ℕ) := Fintype.card Reg * (5*W)

theorem gates_eq (W : ℕ) : gates W = 55*W := by
  rw [gates, show Fintype.card Reg = 11 by decide]; ring

/-- The three word arrays are the old bank, the supplied increments and the
new bank. The gate count sums the costs actually returned by all adders. -/
theorem Writes.spec {W : ℕ} {p inc z : Bank} (h : Writes W p inc z) :
    let out := fun i => ripple (word W (p i)) (word W (inc i)) false
    (∑ i, (word W (p i)).length) = 11*W ∧
    (∑ i, (word W (inc i)).length) = 11*W ∧
    (∑ i, (out i).1.length) = 11*W ∧
    (∑ i, (out i).2.2) = gates W ∧
    ∀ i, value (word W (p i)) = p i ∧ value (word W (inc i)) = inc i ∧
      value (out i).1 = z i ∧ (out i).2.1 = false := by
  obtain ⟨old, add, new, update⟩ := h
  simp only [update, word_length, Finset.sum_const, Finset.card_univ, smul_eq_mul, gates,
    show Fintype.card Reg = 11 by decide, true_and, and_true]
  exact fun i => ⟨value_word (old i), value_word (add i), value_word (new i)⟩

private theorem transition (W : ℕ) {p inc z : Bank} (eq : z = p + inc) :
    p ≤ z ∧ (Fits W z → Writes W p inc z) := by
  subst z
  refine ⟨fun _ => Nat.le_add_right .., fun fit => ⟨fun i => (Nat.le_add_right ..).trans_lt
    (fit i), fun i => (Nat.le_add_left ..).trans_lt (fit i), fit, fun i => ?_⟩⟩
  exact ripple_word W (p i) (inc i) false (fit i)

private theorem Fits.down {W : ℕ} {p z : Bank} (f : Fits W z) (le : p ≤ z) : Fits W p :=
  fun i => (le i).trans_lt (f i)

variable {d k L Q W : ℕ} {bs : List Bool} {sites : Fin Q → List Bool} {xs : List Bool}

def rowDelta (data : ℕ) (t : Result) (u : Reads) : Bank :=
  bank data 0 0 ⟨1, t.evaluations, t.adds, t.muls, t.comparisons⟩ u

def leafDelta (ok : Bool) : Bank := bank 0 ok.toNat 1 ⟨0,0,0,0,0⟩ Reads.zero

def test (d k : ℕ) (bs : List Bool) (sites : Fin Q → List Bool) (xs : List Bool) (i : Fin L) :=
  checkRow bs sites (decode d k L xs i)

def RowWrite (W kept visits x : ℕ) (a : Work) (p : Reads) (data : ℕ) (t : Result) (u : Reads) :=
  Writes W (bank x kept visits a p) (rowDelta data t u)
    (bank (x+data) kept visits (a.charge t) (p.add u))

/-- The second `Reads` argument at a row boundary is cumulative, not reset on
rejection. Both constructors with a tested row require a complete bank write. -/
inductive Rows (W d k : ℕ) (bs : List Bool) (sites : Fin Q → List Bool) (xs : List Bool)
    (kept visits : ℕ) : List (Fin L) → ℕ → Work → Reads → ℕ → Work → Reads → ℕ → Prop where
  | nil (x a p) : Rows W d k bs sites xs kept visits [] x a p x a p 0
  | reject {i is x a p t u} : Check d k bs sites xs i t u →
      (test d k bs sites xs i).1 ≠ true →
      RowWrite W kept visits x a p (test d k bs sites xs i).2 t u →
      Rows W d k bs sites xs kept visits (i :: is) x a p
        (x+(test d k bs sites xs i).2) (a.charge t) (p.add u) (gates W)
  | pass {i is x a p t u y z r g} : Check d k bs sites xs i t u →
      (test d k bs sites xs i).1 = true →
      RowWrite W kept visits x a p (test d k bs sites xs i).2 t u →
      Rows W d k bs sites xs kept visits is
        (x+(test d k bs sites xs i).2) (a.charge t) (p.add u) y z r g →
      Rows W d k bs sites xs kept visits (i :: is) x a p y z r (gates W + g)

private theorem charge (W kept visits x : ℕ) (a : Work) (p : Reads) (data : ℕ)
    (t : Result) (u : Reads) :
    let z := bank (x+data) kept visits (a.charge t) (p.add u)
    bank x kept visits a p ≤ z ∧ (Fits W z → RowWrite W kept visits x a p data t u) := by
  apply transition
  funext i
  cases i <;> rfl

private theorem plus_assoc (p b u : Reads) : p.add (b.add u) = (p.add b).add u := by
  simp [Reads.add, Nat.add_assoc]

private theorem rows_spec {is : List (Fin L)} {a z b}
    (r : History d k bs sites xs is a z b) (W kept visits x : ℕ) (p : Reads) :
    let y := (history bs sites (decode d k L xs) is x).2
    let endBank := bank y kept visits z (p.add b)
    bank x kept visits a p ≤ endBank ∧ (Fits W endBank →
      Rows W d k bs sites xs kept visits is x a p y z (p.add b) (gates W * (z.rows-a.rows))) := by
  induction r generalizing x p with
  | nil a =>
    simp only [history, Nat.sub_self, Nat.mul_zero]
    exact ⟨le_rfl, fun _ => .nil ..⟩
  | @reject i is a t u row fail =>
    simp only [history, ite_eq_right fail]
    have h := charge W kept visits x a p (test d k bs sites xs i).2 t u
    rw [show (a.charge t).rows - a.rows = 1 by simp [Work.charge], Nat.mul_one]
    exact ⟨h.1, fun fit => .reject row fail (h.2 fit)⟩
  | @pass i is a t u z b row ok _ ih =>
    simp only [history, ok, ite_true, plus_assoc p u b]
    obtain ⟨first, write⟩ := charge W kept visits x a p (test d k bs sites xs i).2 t u
    obtain ⟨last, rest⟩ := ih (x+(test d k bs sites xs i).2) (p.add u)
    refine ⟨first.trans last, fun fit => ?_⟩
    have le : (a.charge t).rows ≤ z.rows := last .rows
    have eq : z.rows - a.rows = 1 + (z.rows - (a.charge t).rows) := by
      simp only [Work.charge] at le ⊢; omega
    rw [eq, Nat.mul_add, Nat.mul_one]
    exact .pass row ok (write (fit.down last)) (rest fit)

def stateBank (s : State k L) (a : Work) (p : Reads) (visits : ℕ) : Bank :=
  bank s.2 s.1.length visits a p

/-- A visit writes `visits+1` even on rejection or an empty history. The
second child starts from the full state left by the first child. -/
inductive Stored (W d k : ℕ) (bs : List Bool) (sites : Fin Q → List Bool) :
    ℕ → List Bool → State k L → Work → Reads → ℕ → State k L → Work → Reads → ℕ → ℕ → Prop where
  | leaf {xs s a p visits z r g t} :
      history bs sites (decode d k L xs) (List.finRange L) s.2 = t →
      Rows W d k bs sites xs s.1.length visits (List.finRange L) s.2 a p t.2 z r g →
      Writes W (bank t.2 s.1.length visits z r) (leafDelta t.1)
        (stateBank (visit bs sites s (decode d k L xs)) z r (visits+1)) →
      Stored W d k bs sites 0 xs s a p visits (visit bs sites s (decode d k L xs))
        z r (visits+1) (g + gates W)
  | branch {n xs s a p v t c b u y z r l g f} :
      Stored W d k bs sites n (false :: xs) s a p v t c b u g →
      Stored W d k bs sites n (true :: xs) t c b u y z r l f →
      Stored W d k bs sites (n+1) xs s a p v y z r l (g+f)

/-- A terminal bound suffices *because* every prefix is monotone, including
the row that terminates a history. No bound on intermediate states is assumed. -/
theorem run_storage {n s a t z b} (run : Run (L := L) d k bs sites n xs s a t z b)
    (W visits : ℕ) (p : Reads) :
    let endBank := stateBank t z (p.add b) (visits+2^n)
    stateBank s a p visits ≤ endBank ∧ (Fits W endBank →
      Stored W d k bs sites n xs s a p visits t z (p.add b) (visits+2^n)
        (gates W * (z.rows-a.rows + 2^n))) := by
  induction run generalizing visits p with
  | @leaf xs s a z b r =>
    let w := decode d k L xs
    let t := history bs sites w (List.finRange L) s.2
    obtain ⟨first, rows⟩ := rows_spec r W s.1.length visits s.2 p
    have eq : stateBank (visit bs sites s w) z (p.add b) (visits+1) =
        bank t.2 s.1.length visits z (p.add b) + leafDelta t.1 := by
      have len : (visit bs sites s w).1.length = s.1.length + t.1.toNat := by
        change (if t.1 then w :: s.1 else s.1).length = _
        cases t.1 <;> simp
      unfold stateBank
      rw [len]
      funext i
      cases i <;> rfl
    obtain ⟨last, write⟩ := transition W eq
    simp only [pow_zero, Nat.mul_add, Nat.mul_one]
    exact ⟨first.trans last, fun fit => .leaf rfl (rows (fit.down last)) (write fit)⟩
  | @branch n xs s a t c y z b u _ _ left right =>
    obtain ⟨first, l⟩ := left visits p
    obtain ⟨last, r⟩ := right (visits+2^n) (p.add b)
    have ha : a.rows ≤ c.rows := first .rows
    have hc : c.rows ≤ z.rows := last .rows
    have cost : z.rows-a.rows + 2^(n+1) =
        (c.rows-a.rows + 2^n) + (z.rows-c.rows + 2^n) := by
      rw [pow_succ]; omega
    dsimp only
    rw [cost, Nat.mul_add, plus_assoc,
      show visits + 2^(n+1) = visits + 2^n + 2^n by rw [pow_succ]; omega]
    exact ⟨first.trans last, fun fit => .branch (l (fit.down last)) (r fit)⟩

/-- The witnesses identify the same canonical enumeration, its ordered
output and its actual row, leaf and search counters. The last five gates per
bit are for adding the one modulus-search bill to the filter bill. -/
def Recorded (hq : Q ≤ 2^d) (k L W G extra : ℕ) : Prop :=
  ∃ (J : Type) (_ : Field J) (_ : Fintype J) (_ : DecidableEq J)
    (size : Fintype.card J = 2^d) (m : Codec J d) (nodes : Fin Q ↪ J)
    (s : State k L) (b : Reads),
    let w := width d k L
    let sites := fun i : Fin Q => (alphabet d (Fin.castLE hq i)).val
    let t := BinaryRadix.canonical hq k L
    let a := HistoryFilter.generate nodes (m.rank size) k L
    let r := (RowComparisons.generate nodes (m.rank size) k L).2
    let setup := (BinaryRemainder.findBits d).2
    let bill := gates W * (r.rows + 2^w)
    Run d k m.bs sites w [] ([], 0) ⟨0,0,0,0,0⟩ s r b ∧
    Stored W d k m.bs sites w [] ([], 0) ⟨0,0,0,0,0⟩ Reads.zero 0 s r b (2^w) bill ∧
    Fits W (stateBank s r b (2^w)) ∧
    t = (some s.1.reverse, setup + s.2) ∧ s.1.reverse = a.kept.map m.encode ∧
    r.rows = a.rows ∧ G = total d t.2 r.rows b s.1.reverse ∧
    setup < 2^W ∧ t.2 < 2^W ∧
    ripple (word W setup) (word W s.2) false = (word W t.2, false, 5*W) ∧
    extra = bill + 5*W

private theorem empty_add (b : Reads) : Reads.zero.add b = b := by
  simp [Reads.zero, Reads.add]

theorem accounted_storage {hq : Q ≤ 2^d} {G : ℕ} (acc : Accounted hq k L G)
    (fit : G < 2^W) (pairs : 2^width d k L * L * Q.choose 2 < 2^W) :
    ∃ extra, Recorded hq k L W G extra ∧ extra ≤ 55*W*G + 5*W := by
  obtain ⟨J, _, _, _, size, m, nodes, s, b, _, run, eq, out, count, rows, requests,
    _, _, _, cost⟩ := acc
  let w := width d k L
  let r := (RowComparisons.generate nodes (m.rank size) k L).2
  let setup := (BinaryRemainder.findBits d).2
  let t := BinaryRadix.canonical hq k L
  have valid : r.Valid Q k := (RowComparisons.generate_spec nodes (m.rank size) k L).2.2.2
  have cmp := valid.2.2.2.1.trans_lt ((Nat.mul_le_mul_right _ rows).trans_lt pairs)
  have data : t.2 = setup + s.2 := congrArg Prod.snd eq
  have ha : r.adds ≤ b.requests := by rw [valid.2.1, requests]; exact Nat.mul_le_mul_left _ (by omega)
  have hm : r.muls ≤ b.requests := by rw [valid.2.2.1, requests]; exact Nat.mul_le_mul_left _ (by omega)
  have he : r.evaluations ≤ b.requests := by rw [requests]; exact Nat.le_mul_of_pos_right _ (by omega)
  have bounds : t.2 + (b.cells+b.copies) + b.requests + r.rows + 2^w +
      s.1.length ≤ G := by
    have le := Nat.le_mul_of_pos_right s.1.reverse.length
      (show 0 < 2 + L*(k+1) + outputReads d k L by omega)
    rw [cost]
    unfold total
    rw [List.length_reverse] at le
    dsimp only [t, r, w]
    rw [List.length_reverse]
    omega
  have leaves : 0 < 2^w := Nat.pow_pos (by decide)
  have endFit : Fits W (stateBank s r b (2^w)) := by
    intro i
    cases i <;> simp only [stateBank, bank] <;> omega
  have store := (run_storage run W 0 Reads.zero).2
  simp only [empty_add, zero_add, Nat.sub_zero] at store
  have small : t.2 < 2^W := by omega
  refine ⟨_, ⟨J, inferInstance, inferInstance, inferInstance, size, m, nodes, s, b,
    run, store endFit, endFit, eq, out, count, cost, by change setup < _; omega, small, ?_, rfl⟩, ?_⟩
  · change ripple (word W setup) (word W s.2) false = (word W t.2, false, 5*W)
    rw [data]
    exact ripple_word _ _ _ _ (by simp only [Bool.toNat_false, Nat.add_zero]; omega)
  · rw [gates_eq]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (show r.rows + 2^w ≤ G by omega)) _

open Filter GrowingErosion

private theorem extra_cost {l w G extra : ℕ} (large : 6 ≤ l) (length : w+6*l+1 ≤ 2^l)
    (cost : G ≤ 2^(w+6*l)) (fee : extra ≤ 55*(w+6*l+1)*G + 5*(w+6*l+1)) :
    G + extra ≤ 2^(w+8*l) := by
  let N := 2^l
  let B := 2^(w+6*l)
  have big : 64 ≤ N := Nat.pow_le_pow_right (by decide : 0 < 2) large
  have pos : 0 < B := Nat.pow_pos (by decide)
  calc
    _ ≤ B + (55*N*B + 5*N) :=
      Nat.add_le_add cost (fee.trans (Nat.add_le_add
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ length) cost) (Nat.mul_le_mul_left _ length)))
    _ ≤ 61*N*B := by
      have left := Nat.le_mul_of_pos_left B (by omega : 0 < N)
      have right := Nat.le_mul_of_pos_right N pos
      nlinarith
    _ ≤ N*N*B := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = _ := by
      unfold N B
      rw [← pow_add, ← pow_add]
      congr 1
      omega

/-- On the manuscript schedule, `W = w+6*l+1` bits per register suffice,
including when the terminal count attains a power of two. The enlarged bill
still fits the pair-sweep exponent. This charges just the cumulative additions
and the final setup addition on top of `GrowingVisit.total`. -/
theorem eventual_storage (C : ℕ) {a : ℝ} (ap : 0 ≤ a) (al : a < 1/2) :
    ∀ᶠ l : ℕ in atTop, ∃ (hq : q l ≤ 2^(l-1)) (G extra : ℕ),
      let w := width (l-1) (h l) (steps C a l)
      let W := w + 6*l + 1
      Accounted hq (h l) (steps C a l) G ∧ Recorded hq (h l) (steps C a l) W G extra ∧
      W ≤ 2^l ∧ extra ≤ 55*W*G + 5*W ∧
      G + extra ≤ 2^(w+8*l) ∧ G + extra ≤ 2^(removed C a l / 8) ∧
      ∀ n : ℕ, 2^l ≤ n →
        (G + extra)^2 * 2^(n - removed C a l + 1) ≤ 2^(n - target C a l / 4) := by
  filter_upwards [eventual_cost C ap al, eventual_conditions C ap al, eventually_ge_atTop 6,
    overhead 16, (stages_grow C ap al).eventually (eventually_ge_atTop 8)]
    with l cost ok large cheap enough
  obtain ⟨hq, G, acc, bill, _, _⟩ := cost
  let w := width (l-1) (h l) (steps C a l)
  let W := w + 6*l + 1
  have rem : removed C a l ≤ 2^l := (IteratedErosion.rounded_size (s := target C a l)
    ok.positive).1.trans ((Nat.le_add_right _ _).trans ok.space)
  have L : steps C a l ≤ removed C a l := Nat.le_mul_of_pos_left _ ok.positive
  have pairs : (q l).choose 2 ≤ M l := by have := ok.collisions; omega
  have pool : M l ≤ 2^l := Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
  have cheap' : 8*(2*l)*(h l+1) ≤ q l := by rw [← Nat.mul_assoc]; exact cheap
  have scale : 8*(2*l*((h l+1)*steps C a l)) ≤ removed C a l := by
    simpa only [removed, Nat.mul_assoc] using Nat.mul_le_mul_right (steps C a l) cheap'
  have room : w + 8*l ≤ 2*l*((h l+1)*steps C a l) := by
    have eight : 8 ≤ (h l+1)*steps C a l := enough.trans (Nat.le_mul_of_pos_left _ (by omega))
    unfold w width
    rw [Nat.mul_assoc (l-1), Nat.mul_comm 8, Nat.mul_assoc 2, Nat.two_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.sub_le ..)) (Nat.mul_le_mul_left _ eight)
  have len : W ≤ 2^l := by unfold W; omega
  have gap : 2^(w+6*l) < 2^W := by
    unfold W
    rw [pow_succ]
    have : 0 < 2^(w+6*l) := Nat.pow_pos (by decide)
    omega
  have bound : 2^w * steps C a l * (q l).choose 2 < 2^W := by
    apply lt_of_le_of_lt _ gap
    apply (Nat.mul_le_mul (Nat.mul_le_mul_left _ (L.trans rem)) (pairs.trans pool)).trans
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨extra, stored, fee⟩ := accounted_storage acc (bill.trans_lt gap) bound
  have joint := extra_cost (w := w) large len bill fee
  refine ⟨hq, G, extra, acc, stored, len, fee, joint,
    joint.trans (Nat.pow_le_pow_right (by decide) (by omega)), ?_⟩
  intro n hn
  have saving : 2*(2*l*((h l+1)*steps C a l)) + target C a l / 4 + 1 ≤ removed C a l :=
    IteratedErosion.schedule_gap ok.positive ok.scale ok.large cheap'
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left joint 2)).trans
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end LeakyCovers.VisitStorage
