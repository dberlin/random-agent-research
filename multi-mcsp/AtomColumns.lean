module

public import AtomMiddle
public import UnorderedGap

@[expose] public section
noncomputable section
namespace Multi.UnorderedGap.Atoms
open Finset Lookup Schedule Classical

abbrev dim (s : ℕ) := middle (rows s (arity s))
abbrev count (s : ℕ) := rows s (arity s)
abbrev R (s : ℕ) := Fin (count s)
abbrev A (s : ℕ) := Fin (atoms s)
abbrev D (s : ℕ) := Fin (dim s)
abbrev Data (s : ℕ) := Fin (dim s + 1)
abbrev Bit := Fin 2

lemma room_for (s : ℕ) : count s ≤ (masks (dim s) (dim s/2) (dim s/2)).card := by
  rw [middle_size]
  exact (least (count s)).1

def address (s : ℕ) (r : R s) :=
  binaryCode (dim s) (select _ (r.castLE (room_for s))).val

lemma address_weight (s : ℕ) (r : R s) : (address s r).card = dim s / 2 := by
  have h := (mem_filter.mp (selected _ (r.castLE (room_for s))).1).2
  exact le_antisymm h.2 h.1

lemma address_inj (s : ℕ) : Function.Injective (address s) := by
  intro i j h
  have e : select _ (i.castLE (room_for s)) = select _ (j.castLE (room_for s)) :=
    Fin.ext (binaryCode_inj (select _ (i.castLE (room_for s))).isLt
      (select _ (j.castLE (room_for s))).isLt h)
  apply Fin.ext
  exact (selected _ (i.castLE (room_for s))).2.symm.trans
    ((congrArg (rank _) e).trans (selected _ (j.castLE (room_for s))).2)

abbrev Slot (s : ℕ) := Fin (dim s + 2) × R s × Bit × A s
abbrev Point (s : ℕ) := Bit × Bit × Fin (2^dim s)

def slots (s : ℕ) := (dim s+2) * (count s * (2*atoms s))
def cube (s : ℕ) := 2 * (2*2^dim s)

def numbering (s : ℕ) : Slot s ≃ Fin (slots s) :=
  (Equiv.prodCongr (Equiv.refl _)
    ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv)).trans finProdFinEquiv

def coordinates (s : ℕ) : Point s ≃ Fin (cube s) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

/-- A slot is a possible column, not necessarily an effective gate.
    Empty conjunction prefixes and disjunctions with no terms are skipped. -/
def enabled (s : ℕ) (u : Slot s) :=
  let t := u.1.val
  let r := u.2.1
  let i := u.2.2.2
  (t < dim s ∧ tests s r i ∧ ∃ j : D s, j.val ≤ t ∧ j ∈ address s r) ∨
  (t = dim s ∧ ∃ a : R s, a.val ≤ r.val ∧ tests s a i) ∨ t = dim s + 1

def guardBit (s : ℕ) (b : Bit) : Table (Data s) :=
  fun z X => (b.val = 0 ∧ z = true) ∨ (b.val = 1 ∧ 0 ∈ X)

def term (s : ℕ) (r : R s) (t : ℕ) : Table (Data s) :=
  fun _ X => ∀ j : D s, j.val < t → j ∈ address s r → j.succ ∈ X

def union (s : ℕ) (i : A s) (k : ℕ) : Table (Data s) :=
  fun z X => ∃ r : R s, r.val < k ∧ tests s r i ∧ term s r (dim s) z X

def side (s : ℕ) (i : A s) (b : Bit) (k : ℕ) := both (guardBit s b) (union s i k)

def atom (s : ℕ) (i : A s) := either (side s i 0 (count s)) (side s i 1 (count s))

def column (s : ℕ) (u : Slot s) :=
  let t := u.1.val
  let r := u.2.1
  let b := u.2.2.1
  let i := u.2.2.2
  if t < dim s then both (guardBit s b) (term s r (t+1))
  else if t = dim s then side s i b (r.val+1) else atom s i

end Multi.UnorderedGap.Atoms
