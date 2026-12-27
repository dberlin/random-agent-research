module

public import AnsweringTape
public import FamilyStored

@[expose] public section

/-! The input boundary is `Printer`: parsing is part of the external printer,
not a bit-string parser proved here. Enumeration and cap validation are charged
as one polynomial primitive per slot, **including** unsuccessful outputs. After
that boundary the records are the explicit indexed input of `FamilyStored`.
The proof identifies its result with the reference list; the program never
calls the reference solver. -/

namespace ThresholdCounting.TapeConsumer
open AnsweringTape Counted Finset ProductPanel

variable {n C v q p d : ℕ}

/-- Exact cost of building an indexed output by one traversal of the keys. -/
lemma fill_cost {I A : Type} [DecidableEq I] [Fintype I] (o : Order I)
    (f : I → Counted A) (a : A) :
    (Families.cfillD (Q := fun _ => A) f (fun _ => a) o.items).cost =
      (∑ i, (f i).cost) + Fintype.card I := by
  rw [← o.complete, List.sum_toFinset _ o.unique, ← o.length]
  generalize o.items = xs
  induction xs with
  | nil => simp [Families.cfillD]
  | cons i xs ih =>
    simp only [Families.cfillD, bind_cost, tick_cost, pure_cost, ih, List.map_cons,
      List.sum_cons, List.length_cons]
    omega

variable (P : Printer n C v q) (c : Caps v p) (d u : ℕ)

/-- `u` specifies the tariff for enumeration and validation, not a proved
complexity of a parser. The clock is evaluated on the actual parsed payload. -/
def loadOne (i : Index n C) : Counted (Record v d) := do
  let o ← (⟨P.run i, P.time i⟩ : Counted (Option (Record v v)))
  tick ((Record.common v p + (o.map Record.payload).getD 0) ^ u)
  pure ((check c d o).getD (Record.blank v d))

def load : Counted (Index n C → Record v d) :=
  Families.cfillD (Q := fun _ => Record v d) (loadOne P c d u)
    (fun _ => Record.blank v d) (indexOrder n C).items

theorem load_val : (load P c d u).val = AnsweringTape.slot P c d := by
  rw [load, Families.cfillD_val]
  rfl

theorem load_cost : (load P c d u).cost = preparation P p u + Fintype.card (Index n C) := by
  rw [load, fill_cost]
  simp only [loadOne, bind_cost, tick_cost, pure_cost, Nat.add_zero, preparation]

/-- The dimensions and tables are projected from the stored records, including
zero-comparison records at rejected indices. No printer is available here. -/
def solve {d : ℕ} (p : ℕ) (bank : Index n C → Record v d) : Counted (List (Bits v)) :=
  FamilyStored.run (K := fun i => Fin (bank i).count)
    (J := fun i k => Fin ((bank i).terms k)) (fair v) (letters v) (ord v)
    (fun i => ord (bank i).count) (fun i k => ord ((bank i).terms k)) (indexOrder n C)
    (fun i => (bank i).table) (fun i => (bank i).threshold) (eps_pos p)

/-- Construction includes the measured `FamilySetup.prepare` inside `run`. -/
def build : Counted (List (Bits v)) := do
  let bank ← load P c d u
  solve p bank

lemma solve_slot : solve p (AnsweringTape.slot P c d) =
    FamilyStored.run (fair v) (letters v) (ord v) (ko P c d) (js P c d) (indexOrder n C)
      (tablesOf P c d) (thresholds P c d) (eps_pos p) := rfl

/-- Exact split before taking any polynomial upper bounds. In particular the
inner solver consumes the pattern orders of this very setup. -/
theorem build_cost :
    let data := FamilySetup.prepare (indexOrder n C) (ko P c d) (ord v) (eps p)
    let inner := Close45.cfamList (fair v) (letters v) (ord v) (ko P c d) (js P c d)
      data.val.po (indexOrder n C) (tablesOf P c d) (thresholds P c d) (eps_pos p)
    (build P c d u).cost = preparation P p u + Fintype.card (Index n C) +
      (data.cost + inner.cost) := by
  rw [build, bind_cost, load_cost, load_val, solve_slot, FamilyStored.run_split]

theorem build_val : (build P c d u).val = (List.ofFn (tapes P c d)).reverse := by
  rw [build, bind_val, load_val, solve_slot, FamilyStored.run_val]
  rfl

/-- No nonempty-family hypothesis: the empty witness exists even at `C = 0`.
The single-family maxima are definitionally the lengths and widths of the
validated slots; no size of a joint answer alphabet enters the clock. -/
theorem build_spec :
    let r := build P c d u
    0 < m P c d ∧ r.val.length = m P c d ∧
    (∀ y ∈ r.val, 0 < wordMass (fair v) y) ∧
    (∀ (i : Index n C) (event : (K P c d i → Bool) → Bool),
      |eventFrequency r.val.get (event ∘ Families.answers (tablesOf P c d) (thresholds P c d) i) -
        eventMass (fair v) (event ∘ Families.answers (tablesOf P c d) (thresholds P c d) i)| ≤ eps p) ∧
    r.cost ≤ preparation P p u + Fintype.card (Index n C) +
      (Fintype.card (Index n C) + 1) ^ 60 *
        (maxL P c d + maxB P c d + ⌈1 / eps p⌉₊) ^ (198201 * 2 ^ d) := by
  have : Nonempty (Index n C) := ⟨(fun _ => false, ⟨0, fun _ => false⟩)⟩
  obtain ⟨hp, hl, hs, he, hc⟩ := FamilyStored.families_bit_cost (fair v) (letters v) (ord v)
    (ko P c d) (js P c d) (indexOrder n C) (tablesOf P c d) (thresholds P c d)
    (by intros; unfold fair; norm_num) (fair_total v) (eps_pos p) (eps_le p)
  have split : build P c d u =
      ⟨(solve p (load P c d u).val).val,
        (load P c d u).cost + (solve p (load P c d u).val).cost⟩ := rfl
  rw [split, load_val, load_cost, solve_slot]
  exact ⟨hp, hl, hs, he, Nat.add_le_add_left hc _⟩

#check build_cost
#check build_spec
#print axioms build_cost
#print axioms build_val
#print axioms build_spec

end ThresholdCounting.TapeConsumer
