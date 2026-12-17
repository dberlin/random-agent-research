import Std

/-! Finite Boolean and counting lemmas for sections 1–4 of the research note.
    The tree count fixes both the shape and the set of edges to inspect. -/
namespace SemanticCompression

inductive Label where
  | pos | negL | negR | negBoth | parity
  deriving DecidableEq

namespace Label

def isB : Label → Bool
  | negL | negR | negBoth => true
  | _ => false

def isP : Label → Bool
  | pos => true
  | _ => false

def eval : Label → Bool → Bool → Bool
  | pos, x, y => x && y
  | negL, x, y => !x && y
  | negR, x, y => x && !y
  | negBoth, x, y => !x && !y
  | parity, x, y => xor x y

def sum (f : Label → Nat) := f pos + f parity + f negL + f negR + f negBoth

end Label

/-- Output polarity, constants and projections account for the other
    truth tables; only the `binary` case needs a gate. -/
inductive Basis where
  | zero | left | right | binary (a : Label)

namespace Basis

def eval : Basis → Bool → Bool → Bool
  | zero, _, _ => false
  | left, x, _ => x
  | right, _, y => y
  | binary a, x, y => a.eval x y

/-- Read the table in order 00, 01, 10, 11 and normalize relative to bit 00. -/
def classify (a b c d : Bool) : Bool × Basis :=
  match xor a b, xor a c, xor a d with
  | false, false, false => (a, zero)
  | false, false, true  => (a, binary .pos)
  | false, true, false  => (a, binary .negR)
  | false, true, true   => (a, left)
  | true, false, false  => (a, binary .negL)
  | true, false, true   => (a, right)
  | true, true, false   => (a, binary .parity)
  | true, true, true    => (!a, binary .negBoth)

theorem full_basis (f : Bool → Bool → Bool) :
    ∃ (out : Bool) (op : Basis), ∀ x y, f x y = xor out (op.eval x y) := by
  let z := classify (f false false) (f false true) (f true false) (f true true)
  refine ⟨z.1, z.2, ?_⟩
  have tab : ∀ a b c d : Bool,
      let z := classify a b c d
      a = xor z.1 (z.2.eval false false) ∧ b = xor z.1 (z.2.eval false true) ∧
      c = xor z.1 (z.2.eval true false) ∧ d = xor z.1 (z.2.eval true true) := by decide
  obtain ⟨h₀, h₁, h₂, h₃⟩ := tab (f false false) (f false true) (f true false) (f true true)
  intro x y
  cases x <;> cases y
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃

end Basis

/-- A leaf is a reference. A node's flag selects its edge to its parent;
    the root flag plays no role when counting the whole tree. -/
inductive Tree where
  | leaf
  | node (flag : Bool) (left right : Tree)

namespace Tree

def gates : Tree → Nat
  | leaf => 0
  | node _ l r => l.gates + r.gates + 1

def marked : Tree → Bool
  | leaf => false
  | node b _ _ => b

def checks : Tree → Nat
  | leaf => 0
  | node _ l r => l.checks + r.checks + (l.marked.toNat + r.marked.toNat)

/-- Every gate is independently assigned one of the five labels. -/
def Assignment : Tree → Type
  | leaf => Unit
  | node _ l r => Label × l.Assignment × r.Assignment

/-- Finite sum over the product type of assignments, with one term per choice. -/
def total : (t : Tree) → (t.Assignment → Nat) → Nat
  | leaf, f => f ()
  | node _ l r, f => Label.sum fun a => l.total fun x => r.total fun y => f (a, x, y)

theorem total_mul (t : Tree) (f : t.Assignment → Nat) (c : Nat) :
    t.total (fun z => f z * c) = t.total f * c := by
  induction t with
  | leaf => rfl
  | node b l r ihl ihr => simp only [total, Label.sum, ihr, ihl, Nat.add_mul]

theorem total_const (t : Tree) (c : Nat) : t.total (fun _ => c) = 5 ^ t.gates * c := by
  induction t generalizing c with
  | leaf => simp [total, gates]
  | node b l r ihl ihr =>
    simp only [total, Label.sum, ihr, ihl, gates, Nat.pow_succ, Nat.pow_add]
    rw [Nat.mul_right_comm _ 5 c, Nat.mul_assoc (5 ^ l.gates) (5 ^ r.gates) c]
    omega

/-- The parameter records whether the parent is a positive AND. -/
def passes : (t : Tree) → Bool → t.Assignment → Bool
  | leaf, _, _ => true
  | node b l r, p, (a, x, y) =>
    !(p && b && a.isB) && l.passes a.isP x && r.passes a.isP y

def count (t : Tree) (p : Bool) := t.total fun z => (t.passes p z).toNat

def good (t : Tree) := t.count false

theorem count_pair (l r : Tree) (p : Bool) :
    (l.total fun x => r.total fun y => (l.passes p x && r.passes p y).toNat) =
      l.count p * r.count p := by
  have prod (a b : Bool) : (a && b).toNat = b.toNat * a.toNat := by
    cases a <;> cases b <;> rfl
  simp only [prod, total_mul, count]
  rw [show (fun x => (r.total fun y => (r.passes p y).toNat) * (l.passes p x).toNat) =
      (fun x => (l.passes p x).toNat * (r.total fun y => (r.passes p y).toNat)) from
    funext fun _ => Nat.mul_comm _ _]
  rw [total_mul]

/-- The positive AND constrains both children, XOR constrains neither,
    and all three B labels survive unless this edge is itself forbidden. -/
theorem count_node (b p : Bool) (l r : Tree) :
    (node b l r).count p = l.count true * r.count true +
      (if p && b then 1 else 4) * (l.good * r.good) := by
  unfold good
  rw [count]
  cases b <;> cases p <;>
    simp only [total, Label.sum, passes, Label.isB, Label.isP, Bool.and_false,
      Bool.and_true, Bool.false_and, Bool.true_and, Bool.not_true, Bool.not_false,
      Bool.toNat_false, total_const, Nat.mul_zero, count_pair, ↓reduceIte, Bool.false_eq_true]
    <;> omega

/-- In particular the root of a checked subtree is non-B on at most two
    fifths of the successful assignments. No division or positivity needed. -/
def factor (b : Bool) : Nat := if b then 2 else 5

theorem root_bound (t : Tree) :
    t.count true ≤ t.good ∧ 5 * t.count true ≤ factor t.marked * t.good := by
  induction t with
  | leaf => decide
  | node b l r ihl ihr =>
    have h := Nat.mul_le_mul ihl.1 ihr.1
    unfold good at h ⊢
    cases b <;> simp [count_node, marked, factor, good] <;> omega

private theorem cost_bound (a b : Bool) :
    125 ^ (a.toNat + b.toNat) * (100 + factor a * factor b) ^ 2 ≤
      104 ^ (a.toNat + b.toNat) * 125 ^ 2 := by
  cases a <;> cases b <;> decide

private theorem local_bound (b : Bool) (l r : Tree) :
    125 ^ (l.marked.toNat + r.marked.toNat) * (node b l r).good ^ 2 ≤
      104 ^ (l.marked.toNat + r.marked.toNat) * (5 * (l.good * r.good)) ^ 2 := by
  let j := l.marked.toNat + r.marked.toNat
  let k := 100 + factor l.marked * factor r.marked
  let xy := l.good * r.good
  have hp := Nat.mul_le_mul (root_bound l).2 (root_bound r).2
  rw [Nat.mul_mul_mul_comm, Nat.mul_mul_mul_comm (factor l.marked)] at hp
  have h : 25 * (node b l r).good ≤ k * xy := by
    change 25 * (node b l r).count false ≤ (100 + factor l.marked * factor r.marked) * xy
    rw [count_node, Nat.add_mul]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, xy]
    omega
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 25 ^ 2)
  calc
    _ = 125 ^ j * (25 * (node b l r).good) ^ 2 := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ 125 ^ j * (k * xy) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)
    _ = 125 ^ j * k ^ 2 * xy ^ 2 := by rw [Nat.mul_pow, Nat.mul_assoc]
    _ ≤ 104 ^ j * 125 ^ 2 * xy ^ 2 := Nat.mul_le_mul_right _ (cost_bound _ _)
    _ = 25 ^ 2 * (104 ^ j * (5 * xy) ^ 2) := by
      rw [show (125 : Nat) = 25 * 5 from rfl, Nat.mul_pow 25 5, Nat.mul_pow 5 xy]
      ac_rfl

/-- Squared survival bound, with the restriction applied *only* on flagged
    tree edges. Global graph validity is not used in the count. -/
theorem survival (t : Tree) :
    125 ^ t.checks * t.good ^ 2 ≤ 104 ^ t.checks * (5 ^ t.gates) ^ 2 := by
  induction t with
  | leaf => decide
  | node b l r ihl ihr =>
    let j := l.marked.toNat + r.marked.toNat
    have hchildren := Nat.mul_le_mul ihl ihr
    rw [Nat.mul_mul_mul_comm, Nat.mul_mul_mul_comm (104 ^ l.checks),
      ← Nat.pow_add, ← Nat.pow_add, ← Nat.mul_pow, ← Nat.mul_pow, ← Nat.pow_add] at hchildren
    rw [checks, gates, Nat.pow_add 125 (l.checks + r.checks),
      Nat.pow_add 104 (l.checks + r.checks), Nat.pow_succ 5 (l.gates + r.gates)]
    calc
      _ = 125 ^ (l.checks + r.checks) * (125 ^ j * (node b l r).good ^ 2) := by
        rw [Nat.mul_assoc]
      _ ≤ 125 ^ (l.checks + r.checks) * (104 ^ j * (5 * (l.good * r.good)) ^ 2) :=
        Nat.mul_le_mul_left _ (local_bound b l r)
      _ = (104 ^ j * 5 ^ 2) * (125 ^ (l.checks + r.checks) * (l.good * r.good) ^ 2) := by
        rw [Nat.mul_pow]; ac_rfl
      _ ≤ (104 ^ j * 5 ^ 2) * (104 ^ (l.checks + r.checks) * (5 ^ (l.gates + r.gates)) ^ 2) :=
        Nat.mul_le_mul_left _ hchildren
      _ = _ := by rw [Nat.mul_pow]; ac_rfl

end Tree

/-- Components are AND trees after cutting at signed boundary wires.
    A join uses its internal children positively. -/
structure Literal (α : Type) where
  wire : α
  neg : Bool

inductive Component (α : Type) where
  | atom (a : Literal α)
  | join (left right : Component α)

namespace Component

variable {α : Type}

def boundary : Component α → List (Literal α)
  | atom x => [x]
  | join l r => l.boundary ++ r.boundary

def sign : Component α → Bool
  | atom x => x.neg
  | join _ _ => false

def kind : Bool → Bool → Label
  | false, false => .pos
  | true, false => .negL
  | false, true => .negR
  | true, true => .negBoth

/-- Every internal edge in a component is checked. -/
def shape : Component α → Tree
  | atom _ => .leaf
  | join l r => .node true l.shape r.shape

def labels : (t : Component α) → t.shape.Assignment
  | atom _ => ()
  | join l r => (kind l.sign r.sign, l.labels, r.labels)

def accepted (t : Component α) (p : Bool) := t.shape.passes p t.labels

def eval (v : α → Bool) : Component α → Bool
  | atom x => xor x.neg (v x.wire)
  | join l r => l.eval v && r.eval v

/-- Raw signals before applying the signs at their consumer. -/
def signal (v : α → Bool) : Component α → Bool
  | atom x => v x.wire
  | join l r => l.eval v && r.eval v

theorem join_eval (v : α → Bool) (l r : Component α) :
    (join l r).eval v = (kind l.sign r.sign).eval (l.signal v) (r.signal v) := by
  have h (t : Component α) : t.eval v = xor t.sign (t.signal v) := by
    cases t <;> simp [eval, sign, signal]
  rw [eval, h l, h r]
  cases l.sign <;> cases r.sign <;> simp [kind, Label.eval]

theorem leaves (t : Component α) : t.boundary.length = t.shape.gates + 1 := by
  induction t with
  | atom => rfl
  | join l r ihl ihr =>
    rw [boundary, List.length_append, ihl, ihr, shape, Tree.gates]
    omega

theorem eval_boundary (t : Component α) (v : α → Bool) :
    t.eval v = t.boundary.all (fun x => xor x.neg (v x.wire)) := by
  induction t with
  | atom => simp [boundary, eval]
  | join l r ihl ihr => rw [eval, boundary, List.all_append, ihl, ihr]

theorem eval_perm {s t : Component α} (h : s.boundary.Perm t.boundary) (v : α → Bool) :
    s.eval v = t.eval v := by
  rw [eval_boundary, eval_boundary, Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  simp only [h.mem_iff]

/-- Append literals one at a time on the right of a running conjunction. -/
def chain (t : Component α) : List (Literal α) → Component α
  | [] => t
  | x :: xs => chain (join t (atom x)) xs

theorem chain_boundary (t : Component α) (xs : List (Literal α)) :
    (chain t xs).boundary = t.boundary ++ xs := by
  induction xs generalizing t with
  | nil => simp [chain]
  | cons x xs ih => simp [chain, ih, boundary, List.append_assoc]

private theorem step (t : Component α) (x : Literal α) (p : Bool) :
    (join t (atom x)).accepted p =
      (!(p && (kind t.sign x.neg).isB) && t.accepted (kind t.sign x.neg).isP) := by
  simp [accepted, shape, labels, Tree.passes, sign]

private theorem negatives (t : Component α) (xs : List (Literal α))
    (ok : t.accepted false = true) (neg : ∀ x ∈ xs, x.neg = true) :
    (chain t xs).accepted false = true := by
  induction xs generalizing t with
  | nil => exact ok
  | cons x xs ih =>
    rw [chain]
    apply ih
    · rw [step, neg x (by simp)]
      cases t.sign <;> simp [kind, Label.isP, ok]
    · exact fun y hy => neg y (List.mem_cons_of_mem _ hy)

private theorem positives (t : Component α) (xs : List (Literal α))
    (sg : t.sign = false) (ok : ∀ p, t.accepted p = true)
    (pos : ∀ x ∈ xs, x.neg = false) :
    ∀ p, (chain t xs).accepted p = true := by
  induction xs generalizing t with
  | nil => exact ok
  | cons x xs ih =>
    rw [chain]
    apply ih
    · rfl
    · intro p
      rw [step, sg, pos x (by simp)]
      simp [kind, Label.isB, ok]
    · exact fun y hy => pos y (List.mem_cons_of_mem _ hy)

/-- Construct a left-associated chain, with positive literals first. -/
def rebuild (ps ns : List (Literal α)) (h : ps ++ ns ≠ []) : Component α :=
  match ps, ns with
  | x :: xs, ys => chain (chain (atom x) xs) ys
  | [], x :: xs => chain (atom x) xs
  | [], [] => False.elim (h rfl)

private theorem rebuild_spec (ps ns : List (Literal α)) (h : ps ++ ns ≠ [])
    (pos : ∀ x ∈ ps, x.neg = false) (neg : ∀ x ∈ ns, x.neg = true) :
    (rebuild ps ns h).boundary = ps ++ ns ∧ (rebuild ps ns h).accepted false = true := by
  cases ps with
  | nil =>
    cases ns with
    | nil => exact False.elim (h rfl)
    | cons x xs =>
      constructor
      · simp [rebuild, chain_boundary, boundary]
      · exact negatives (atom x) xs rfl (fun y hy => neg y (List.mem_cons_of_mem _ hy))
  | cons x xs =>
    constructor
    · simp [rebuild, chain_boundary, boundary]
    · apply negatives _ _ _ neg
      exact positives (atom x) xs (pos x (by simp)) (fun _ => rfl)
        (fun y hy => pos y (List.mem_cons_of_mem _ hy)) false

def positive (x : Literal α) := !x.neg

theorem partition (t : Component α) :
    (t.boundary.filter positive ++ t.boundary.filter (fun x => x.neg)).Perm t.boundary := by
  simpa [positive] using List.filter_append_perm positive t.boundary

def normalize (t : Component α) : Component α :=
  rebuild (t.boundary.filter positive) (t.boundary.filter (fun x => x.neg)) (by
    intro h
    have len := (partition t).length_eq
    rw [h, List.length_nil, leaves] at len
    omega)

/-- Rebuilding a component preserves every signed occurrence (including
    multiplicities), its Boolean function and its size, and passes the
    very same forbidden-edge predicate used by `Tree.survival`. -/
theorem normalize_spec (t : Component α) :
    t.normalize.boundary.Perm t.boundary ∧
    (∀ v, t.normalize.eval v = t.eval v) ∧
    t.normalize.shape.gates = t.shape.gates ∧
    t.normalize.shape.passes false t.normalize.labels = true := by
  have spec : t.normalize.boundary =
      t.boundary.filter positive ++ t.boundary.filter (fun x => x.neg) ∧
      t.normalize.accepted false = true := by
    unfold normalize
    apply rebuild_spec
    · intro x hx
      simpa [positive] using (List.mem_filter.mp hx).2
    · exact fun _ hx => (List.mem_filter.mp hx).2
  have perm : t.normalize.boundary.Perm t.boundary := by rw [spec.1]; exact partition t
  refine ⟨perm, eval_perm perm, ?_, spec.2⟩
  have len := perm.length_eq
  rw [leaves, leaves] at len
  exact Nat.succ.inj len

theorem normalize_distinct (t : Component α) (h : (t.boundary.map Literal.wire).Nodup) :
    (t.normalize.boundary.map Literal.wire).Nodup :=
  ((normalize_spec t).1.map Literal.wire).nodup_iff.mpr h

end Component
end SemanticCompression
