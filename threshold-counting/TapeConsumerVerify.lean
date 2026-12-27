module

public import TapeConsumerStored

@[expose] public section

namespace ThresholdCounting.TapeConsumer
open AnsweringTape Counted Finset

variable {n C v q p : ℕ}

/-- Reverse the solver's latest-first output, charging one read and one cons
per word. The result can now be indexed in the reference round order. -/
def restore (xs : List (Bits v)) : Counted (List (Bits v)) :=
  ⟨xs.reverse, 2 * xs.length⟩

structure Row (v : ℕ) where
  flags : List Bool
  first : Option (Bits v)

variable (V : Verifier n v q)

/-- One external verification per stored word, including repetitions. The same
Boolean is stored in the matrix and used to select the first answering tape.
Charge a read, a cons and a branch in addition to the external clock. -/
def scan (x : Bits n) : List (Bits v) → Counted (Row v)
  | [] => pure ⟨[], none⟩
  | y :: ys => do
    let ok ← (⟨V.run x y, V.time x y⟩ : Counted Bool)
    let rest ← scan x ys
    tick 3
    pure ⟨ok :: rest.flags, if ok then some y else rest.first⟩

lemma scan_val (x : Bits n) (xs : List (Bits v)) :
    (scan V x xs).val = ⟨xs.map (V.run x), xs.find? (V.run x)⟩ := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [scan, bind_val, pure_val, ih, List.map_cons, List.find?_cons]
    cases V.run x y <;> rfl

lemma scan_cost (x : Bits n) (xs : List (Bits v)) :
    (scan V x xs).cost = (xs.map (V.time x)).sum + 3 * xs.length := by
  induction xs with
  | nil => simp [scan]
  | cons y ys ih =>
    simp only [scan, bind_cost, tick_cost, pure_cost, ih, List.map_cons, List.sum_cons,
      List.length_cons]
    omega

def matrix (xs : List (Bits v)) : Counted (Bits n → Row v) :=
  Families.cfillD (Q := fun _ => Row v) (fun x => scan V x xs)
    (fun _ => ⟨[], none⟩) (bitsOrder n).items

lemma matrix_val (xs : List (Bits v)) (x : Bits n) :
    (matrix V xs).val x = ⟨xs.map (V.run x), xs.find? (V.run x)⟩ := by
  rw [matrix, Families.cfillD_val]
  exact scan_val V x xs

lemma matrix_cost (xs : List (Bits v)) : (matrix V xs).cost =
    (∑ x, (xs.map (V.time x)).sum) + 3 * (2 ^ n * xs.length) + 2 ^ n := by
  rw [matrix, fill_cost]
  simp only [scan_cost, sum_add_distrib, sum_const, card_univ, smul_eq_mul,
    Bits, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  ring

structure Output (n v : ℕ) where
  words : List (Bits v)
  rows : Bits n → Row v

variable (P : Printer n C v q) (c : Caps v p) (d u : ℕ)

/-- One solver run shared by all inputs. Neither the verifier nor the printer
receives the witnessing score. -/
def run : Counted (Output n v) := do
  let raw ← build P c d u
  let xs ← restore raw
  let rows ← matrix V xs
  pure ⟨xs, rows⟩

theorem run_words : (run V P c d u).val.words = List.ofFn (tapes P c d) := by
  simp only [run, bind_val, pure_val, restore, build_val, List.reverse_reverse]

theorem run_rows (x : Bits n) :
    let r := (run V P c d u).val
    r.rows x = ⟨r.words.map (V.run x), r.words.find? (V.run x)⟩ := by
  simp only [run, bind_val, pure_val, matrix_val]

/-- Equality in the original order, including the selected tape, not just
agreement of the two computations as sets. -/
theorem run_val (x : Bits n) :
    (run V P c d u).val.rows x =
      ⟨List.ofFn (verify P c d V.run x), findTape P c d V.run x⟩ := by
  rw [run_rows, run_words, List.map_ofFn]
  have eq : List.ofFn (tapes P c d) = (List.finRange (m P c d)).map (tapes P c d) := by
    refine List.ext_getElem (by simp) ?_
    intros; simp
  rw [eq, List.find?_map]
  rfl

/-- The paid scan is exactly the sum over the original input/round matrix,
plus list traversal, reversal, selection and output storage. -/
theorem run_cost : (run V P c d u).cost = (build P c d u).cost + verification P c d V +
    2 * m P c d + 3 * (2 ^ n * m P c d) + 2 ^ n := by
  simp only [run, bind_cost, pure_cost, restore, build_val, List.reverse_reverse,
    List.length_reverse, List.length_ofFn, matrix_cost, List.map_ofFn, List.sum_ofFn,
    Function.comp_apply, verification]
  omega

#check run_val
#check run_cost
#print axioms run_words
#print axioms run_rows
#print axioms run_val
#print axioms run_cost

end ThresholdCounting.TapeConsumer
