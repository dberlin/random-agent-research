module

public import Verifier
public import RepairNP

/- `Run.cost` is a hand-assigned operation count. The bounds below concern
   this annotation, not the execution of a machine. For example, `rowRun`
   assigns eight units per row without deriving the cost of function lookup. -/

@[expose] public section
namespace Multi
noncomputable section
open Finset
open scoped Classical
open SignedRepair (Run Poly)

namespace CheckWork
variable {α : Type}

/-- A branch or list step and a Boolean operation. Both operands are charged. -/
def combine (op : Bool → Bool → Bool) (a b : Run Bool) : Run Bool :=
  ⟨op a.value b.value, 2 + a.cost + b.cost⟩

theorem combine_bound {op : Bool → Bool → Bool} {a b : Run Bool} {x y : ℕ}
    (ha : a.cost ≤ x) (hb : b.cost ≤ y) : (combine op a b).cost ≤ 2 + x + y :=
  Nat.add_le_add (Nat.add_le_add_left ha _) hb

/-- Strict folds: a hit never saves the cost of the rest of the scan. -/
def scan (op : Bool → Bool → Bool) (base : Bool) (f : α → Run Bool) : List α → Run Bool
  | [] => ⟨base, 1⟩
  | a :: l => combine op (f a) (scan op base f l)

theorem any_value (f : α → Run Bool) (l : List α) :
    (scan (· || ·) false f l).value = l.any (fun a => (f a).value) := by
  induction l <;> simp_all [scan, combine]

theorem all_value (f : α → Run Bool) (l : List α) :
    (scan (· && ·) true f l).value = l.all (fun a => (f a).value) := by
  induction l <;> simp_all [scan, combine]

def cap (n k : ℕ) := 1 + n * (2 + k)

theorem scan_bound {op : Bool → Bool → Bool} {base : Bool} {f : α → Run Bool}
    {l : List α} {z k : ℕ} (hl : l.length ≤ z) (hf : ∀ a, (f a).cost ≤ k) :
    (scan op base f l).cost ≤ cap z k := by
  refine le_trans (b := cap l.length k) ?_ (Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) _)
  clear hl
  induction l with
  | nil => simp [scan, cap]
  | cons a l ih =>
    rw [scan]
    apply (combine_bound (hf a) ih).trans
    simp only [cap, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

variable {D : Type} [Fintype D]

/-- A source is a pointer to a witness column, the guard bit, or one data
    bit of the indexed row. No source calls another gate recursively. -/
def wires (l : List (Bits D)) : List (Bits D) :=
  (fun p => p.1) :: ((univ : Finset D).toList.map (fun i p => decide (i ∈ p.2)) ++ l)

theorem wires_length (l : List (Bits D)) :
    (wires l).length = Fintype.card D + l.length + 1 := by simp [wires]

theorem wires_eq (l : List (Bits D)) : (wires l).map readBits = sources l := by
  simp [wires, sources, Function.comp_def]
  refine ⟨rfl, fun i => ?_⟩
  funext b r
  simp [readBits, mono]

/-- Charge building the list of source descriptors, not copying their tables. -/
def withWires (l : List (Bits D)) (f : List (Bits D) → Run Bool) : Run Bool :=
  let w := wires l
  let t := f w
  ⟨t.value, 4 * w.length + t.cost⟩

/-- The row allowance covers indexing by guard and mask, reading the proposed
    bit and up to two source bits, applying one connective and comparing. -/
def rowRun (u v : Bits D) : Run Bool :=
  scan (· && ·) true (fun p => ⟨u p == v p, 8⟩) (univ : Finset (Bool × Finset D)).toList

theorem row_value (u v : Bits D) :
    (rowRun u v).value = matchesBits u (readBits v) := by
  simp [rowRun, all_value, matchesBits, printBits, readBits]

theorem row_bound (u v : Bits D) {z : ℕ} (hr : rows D ≤ z) :
    (rowRun u v).cost ≤ cap z 8 := by
  unfold rowRun
  apply scan_bound
  · simpa [rows] using hr
  · exact fun _ => le_rfl

def gateRun (u : Bits D) (l : List (Bits D)) : Run Bool :=
  withWires l fun w =>
    scan (· || ·) false (fun f =>
      combine (· || ·) (rowRun u (fun p => !f p))
        (scan (· || ·) false (fun g =>
          combine (· || ·) (rowRun u (fun p => f p && g p))
            (rowRun u (fun p => f p || g p))) w)) w

theorem gate_value (u : Bits D) (l : List (Bits D)) :
    (gateRun u l).value = checkGate u l := by
  have hn (f : Bits D) : readBits (fun p => !f p) = neg (readBits f) := by
    funext b r; simp [readBits, neg]
  have ha (f g : Bits D) : readBits (fun p => f p && g p) = both (readBits f) (readBits g) := by
    funext b r; simp [readBits, both]
  have ho (f g : Bits D) : readBits (fun p => f p || g p) = either (readBits f) (readBits g) := by
    funext b r; simp [readBits, either]
  simp only [gateRun, withWires, any_value, combine, row_value, hn, ha, ho,
    checkGate, ← wires_eq, List.any_map, Function.comp_def]

def gateCap (z : ℕ) :=
  let r := cap z 8
  4 * z + cap z (2 + r + cap z (2 + r + r))

theorem gate_bound (u : Bits D) (l : List (Bits D)) {z : ℕ} (hr : rows D ≤ z)
    (hw : Fintype.card D + l.length + 1 ≤ z) : (gateRun u l).cost ≤ gateCap z := by
  rw [← wires_length] at hw
  refine Nat.add_le_add (Nat.mul_le_mul_left 4 hw) (scan_bound hw fun f => ?_)
  refine combine_bound (row_bound _ _ hr) (scan_bound hw fun g => ?_)
  exact combine_bound (row_bound _ _ hr) (row_bound _ _ hr)

def programRun : List (Bits D) → Run Bool
  | [] => ⟨true, 1⟩
  | u :: l => combine (· && ·) (gateRun u l) (programRun l)

theorem programRun_value (l : List (Bits D)) : (programRun l).value = checkProgram l := by
  induction l <;> simp_all [programRun, checkProgram, combine, gate_value]

theorem programRun_bound (l : List (Bits D)) {z : ℕ} (hr : rows D ≤ z)
    (hw : Fintype.card D + l.length + 1 ≤ z) : (programRun l).cost ≤ cap z (gateCap z) := by
  have hl : l.length ≤ z := by omega
  refine le_trans (b := cap l.length (gateCap z)) ?_
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) _)
  clear hl
  induction l with
  | nil => simp [programRun, cap]
  | cons u l ih =>
    rw [List.length_cons] at hw
    have h : Fintype.card D + l.length + 1 ≤ z := by omega
    rw [programRun]
    apply (combine_bound (gate_bound u l hr h) (ih h)).trans
    simp only [cap, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

def outputsRun (out l : List (Bits D)) : Run Bool :=
  withWires l fun w => scan (· && ·) true
    (fun u => scan (· || ·) false (rowRun u) w) out

theorem outputsRun_value (out l : List (Bits D)) :
    (outputsRun out l).value = out.all (fun u => (sources l).any (fun f => matchesBits u f)) := by
  simp only [outputsRun, withWires, all_value, any_value, row_value, ← wires_eq, List.any_map,
    Function.comp_def]

theorem outputsRun_bound (out l : List (Bits D)) {z : ℕ} (hr : rows D ≤ z)
    (hw : Fintype.card D + l.length + 1 ≤ z) (ho : out.length ≤ z) :
    (outputsRun out l).cost ≤ 4 * z + cap z (cap z (cap z 8)) := by
  rw [← wires_length] at hw
  exact Nat.add_le_add (Nat.mul_le_mul_left 4 hw)
    (scan_bound ho fun u => scan_bound hw fun f => row_bound u f hr)

end CheckWork
open CheckWork

variable {D : Type} [Fintype D]

/-- Count the unary threshold and witness length, then check every gate and output. -/
def verifyRun (out : List (Bits D)) (s : ℕ) (l : List (Bits D)) : Run Bool :=
  combine (· && ·)
    (combine (· && ·) ⟨decide (l.length ≤ s), l.length + s + 2⟩ (programRun l))
    (outputsRun out l)

/-- Upper bound on the verifier's assigned count for unary-budget input size `z`. -/
def verifyBudget (z : ℕ) :=
  2 + (2 + (z + z + 2) + cap z (gateCap z)) + (4 * z + cap z (cap z (cap z 8)))

theorem verifyBudget_poly : Poly verifyBudget := by
  have c {f : ℕ → ℕ} (p : Poly f) : Poly (fun z => cap z (f z)) :=
    (Poly.const 1).add (Poly.arg.mul ((Poly.const 2).add p))
  have r := c (.const 8)
  have w := (Poly.const 4).mul Poly.arg
  have b := (Poly.const 2).add r
  have g : Poly gateCap := w.add (c (b.add (c (b.add r))))
  have t := (Poly.arg.add Poly.arg).add (.const 2)
  exact ((Poly.const 2).add (((Poly.const 2).add t).add (c g))).add (w.add (c (c r)))

theorem verifyRun_value (out : List (Bits D)) (s : ℕ) (l : List (Bits D)) :
    (verifyRun out s l).value = verify out s l := by
  simp only [verifyRun, verify, programRun_value, outputsRun_value, combine]

theorem verifyRun_cost (out : List (Bits D)) (s : ℕ) (l : List (Bits D))
    (ne : out ≠ []) (hl : l.length ≤ s) :
    (verifyRun out s l).cost ≤ verifyBudget (inputSize out s) := by
  let z := inputSize out s
  have h : rows D ≤ out.length * rows D := Nat.le_mul_of_pos_left _ (List.length_pos_iff.mpr ne)
  have hr : rows D ≤ z := by unfold z inputSize; omega
  have hw : Fintype.card D + l.length + 1 ≤ z := by unfold z inputSize; omega
  have ho : out.length ≤ z := by unfold z inputSize; omega
  have hs : s ≤ z := by unfold z inputSize; omega
  refine combine_bound ?_ (outputsRun_bound out l hr hw ho)
  refine combine_bound ?_ (programRun_bound l hr hw)
  change l.length + s + 2 ≤ z + z + 2
  omega

end
end Multi
