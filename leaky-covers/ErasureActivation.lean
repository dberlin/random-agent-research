module

public import ErasureAddress

@[expose] public section
namespace LeakyCovers.ErasureActivation
open BinaryRow BinaryRadix BinaryVisitCost VisitStorage IncrementCost RowRouter ErasureSource
open ErasureAddress

/-! The clock is a token passed from the enabled site to the next site. On
an edge the entry enable and the returned token gate the eleven fixed
request lines. An OR chain on the actual lines gives the next token. As
in the router, fanout, fixed wiring and constants cost no gates. The
structural recursion that sequences operations is not a clock generator. -/

abbrev Lines := Reg → Bool
abbrev Live (α : Type) := α × Bool × ℕ

def lines (run : Bool) (i : Reg) : Lines := fun j => run && request i j

def ack (p : Lines) : Wire := lanes.foldr (fun j w => join ⟨p j, 1⟩ w) ⟨false, 0⟩

theorem ack_spec (run : Bool) (i : Reg) : ack (lines run i) = ⟨run, 22⟩ := by
  cases run <;> cases i <;> rfl

variable {α : Type} (sink : α → Lines → α)

def edge (enable : Bool) (s : Live α) (i : Reg) : Live α :=
  let p := lines (enable && s.2.1) i
  let a := ack p
  (if a.bit then sink s.1 p else s.1, a.bit, s.2.2 + 1 + a.cost)

theorem edge_off (en : Bool) (s : Live α) (i : Reg) (idle : (en && s.2.1) = false) :
    edge sink en s i = (s.1, false, s.2.2 + 23) := by
  simp only [edge, idle, ack_spec, Bool.false_eq_true, ite_false, Nat.add_assoc]

/-- An arbitrary sink sees the chronological one-hot stream, not just its
histogram. No event list is constructed by `edge`. -/
theorem edge_stream (es : List Reg) (s : α) (g : ℕ) :
    es.foldl (edge sink true) (s,true,g) =
      (es.foldl (fun a i => sink a (request i)) s, true, g + 23*es.length) := by
  induction es generalizing s g with
  | nil => simp
  | cons i es ih =>
    have step : edge sink true (s,true,g) i = (sink s (request i),true,g+23) := by
      simp only [edge, Bool.true_and, ack_spec, ite_true, Nat.add_assoc]
      rfl
    rw [List.foldl_cons, step, ih, List.foldl_cons, List.length_cons, Nat.mul_succ]
    rw [Nat.add_right_comm, Nat.add_assoc]

def deliver (W : ℕ) (s : Local) (p : Lines) : Local :=
  let t := bus p
  (tick W s.1 t.1, s.2+t.2)

variable {A W d k L Q : ℕ} {bs xs : List Bool} {hq : Q ≤ 2^d}

/-- Build the parameter registers from unary lengths. Inside the loops only
zero words, these registers and successive ripple outputs are needed. -/
def count (A : ℕ) : ℕ → List Bool × ℕ
  | 0 => (word A 0, 0)
  | n+1 =>
    let t := count A n
    let r := ripple t.1 (word A 0) true
    (r.1, t.2 + r.2.2)

theorem count_spec {n : ℕ} (fit : n < 2^A) : count A n = (word A n, 5*A*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have step := ripple_word A n 0 true fit
    simp only [count, ih (by omega), step, Nat.mul_succ]
    rfl

private theorem down_zero (A : ℕ) :
    down (word A 0) true = (List.replicate A true, true, 3*A) := by
  induction A <;> simp_all [word, down, List.replicate_succ, Nat.mul_succ]

private theorem down_price (xs : List Bool) (b : Bool) : (down xs b).2.2 = 3*xs.length := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih => simp only [down, ih, List.length_cons, Nat.mul_succ]

/-- Two borrow trials distinguish the zero/one-node shortcut without a
natural-number comparison in the filter. -/
def many (quota : List Bool) : Wire :=
  let a := down quota true
  let b := down a.1 true
  ⟨!(a.2.1 || b.2.1), a.2.2+b.2.2+2⟩

theorem many_spec (fit : Q < 2^A) : many (word A Q) = ⟨decide (¬ Q ≤ 1), 6*A+2⟩ := by
  cases Q with
  | zero => simp [many, down_zero, down_price]; omega
  | succ n =>
    rw [many, down_succ fit]
    cases n with
    | zero => simp [down_zero]; omega
    | succ n => simp [down_succ (show n+1 < 2^A by omega)]; omega

structure Config where
  size : List Bool
  cols : List Bool
  nodes : List Bool
  rows : List Bool
  check : Bool

def prepare (A d k Q L : ℕ) : Config × ℕ :=
  let u := count A d
  let v := count A (k+1)
  let j := count A Q
  let i := count A L
  let r := many j.1
  (⟨u.1,v.1,j.1,i.1,r.bit⟩,u.2+v.2+j.2+i.2+r.cost)

def config (A d k Q L : ℕ) : Config :=
  ⟨word A d, word A (k+1), word A Q, word A L, decide (¬ Q ≤ 1)⟩

def initCost (A d k Q L : ℕ) := 5*A*(d+(k+1)+Q+L) + (6*A+2)

structure Room (A d k Q L : ℕ) : Prop where
  size : d < 2^A
  cols : k+1 < 2^A
  nodes : Q < 2^A
  rows : L < 2^A
  width : BinaryRadix.width d k L < 2^A

theorem prepare_spec (r : Room A d k Q L) :
    prepare A d k Q L = (config A d k Q L, initCost A d k Q L) := by
  simp only [prepare, count_spec r.size, count_spec r.cols, count_spec r.nodes,
    count_spec r.rows, many_spec r.nodes, config, initCost, Nat.mul_add]

structure Step where
  active : Bool
  next : List Bool
  left : List Bool
  cost : ℕ

/-- The next index and remaining quota are clocked in parallel. The
borrow inhibits a request on a depleted quota. -/
def advance (A : ℕ) (go : Bool) (idx quota : List Bool) : Step :=
  let t := down quota true
  let en := go && !t.2.1
  let up := ripple idx (word A 0) en
  ⟨en, up.1, t.1, t.2.2 + 2 + up.2.2⟩

def stepCost (A : ℕ) := 8*A+2

theorem advance_spec {i n : ℕ} (hi : i+1 < 2^A) (hn : n+1 < 2^A) :
    advance A true (word A i) (word A (n+1)) =
      ⟨true, word A (i+1), word A n, stepCost A⟩ := by
  have step : ripple (word A i) (word A 0) true = (word A (i+1),false,5*A) :=
    ripple_word A i 0 true hi
  simp [advance, down_succ hn, step, stepCost]; omega

/-- Big-endian field elements are wired from the low `d` counter lanes. -/
def node (d : ℕ) (idx : List Bool) := (idx.take d).reverse

def nodes (hq : Q ≤ 2^d) (j : Fin Q) := (alphabet d (Fin.castLE hq j)).val

private theorem digit (A x j : ℕ) (hj : j < A) :
    (word A x)[j]'(by rw [word_length]; exact hj) = (x / 2^j % 2 == 1) := by
  induction A generalizing x j with
  | zero => omega
  | succ A ih =>
    cases j with
    | zero => rw [Bool.eq_iff_iff]; simp [word]
    | succ j =>
      simp only [word, List.getElem_cons_succ, ih (x/2) j (by omega), Nat.div_div_eq_div_mul,
        pow_succ']

theorem node_spec (size : d ≤ A) (hq : Q ≤ 2^d) (j : Fin Q) :
    node d (word A j.val) = nodes hq j := by
  have eq : nodes hq j = List.ofFn (fun i : Fin d => j.val / 2^i.rev.val % 2 == 1) :=
    List.Vector.toList_ofFn (fun i : Fin d =>
      finTwoEquiv (finFunctionFinEquiv.symm (Fin.castLE hq j) i.rev))
  rw [node, eq]
  apply List.ext_getElem
  · simp [word_length, min_eq_left size]
  intro i _ hi
  rw [List.length_ofFn] at hi
  rw [List.getElem_reverse, List.getElem_take, List.getElem_ofFn]
  simp only [List.length_take, word_length, min_eq_left size]
  exact digit A j.val (d - 1 - i) (by omega) |>.trans (by rw [Nat.sub_sub, Nat.add_comm 1 i]; rfl)

/-- Index order is only an invariant of the simulation. No `Fin` list is
passed to the generated loop. -/
def Consecutive (start : ℕ) (is : List (Fin L)) : Prop :=
  ∀ i (h : i < is.length), (is[i]).val = start+i

theorem consecutive_range (L : ℕ) : Consecutive 0 (List.finRange L) := by
  intro i h
  simp

theorem Consecutive.head {j : Fin L} {js : List (Fin L)} {start : ℕ}
    (h : Consecutive start (j :: js)) : j.val = start := h 0 (by simp)

theorem Consecutive.tail {j : Fin L} {js : List (Fin L)} {start : ℕ}
    (h : Consecutive start (j :: js)) : Consecutive (start+1) js := by
  intro i hi
  have e := h (i+1) (by simp [hi])
  rw [List.getElem_cons_succ] at e
  exact e.trans (by omega)

example : node 3 (count 4 3).1 = [false,true,true] := by decide
example : (advance 3 true (word 3 4) (word 3 0)).active = false := by decide

#check edge_stream
#print axioms edge_stream
#check node_spec
#print axioms node_spec

end LeakyCovers.ErasureActivation
