module

public import Circuit
public import EvenPairing

/-!
# Restrictions of the addresses: shared definitions

Partial assignments of address bits, adaptive exposure strategies, the cube of
address assignments left by a restriction and the conditional correlation on
it. Only definitions are here; the lemmas are in the files that import this.
-/

@[expose] public section

namespace SelectiveLookup

open Finset

/-- An assignment of all `B` addresses. -/
abbrev Addr (b B : ℕ) := Fin B → Word b

/-- A partial assignment of address bits: `none` means not yet exposed. -/
abbrev PA (b B : ℕ) := Fin B → Fin b → Option Bool

namespace PA

variable {b B : ℕ}

/-- Nothing exposed. -/
def empty : PA b B := fun _ _ => none

/-- Expose bit `j` of address `i` with value `v`. -/
def set (π : PA b B) (i : Fin B) (j : Fin b) (v : Bool) : PA b B :=
  Function.update π i (Function.update (π i) j (some v))

/-- The full assignment `X` agrees with the exposed bits. -/
def Agrees (π : PA b B) (X : Addr b B) : Prop := ∀ i j v, π i j = some v → X i j = v

/-- The word `a` agrees with the exposed bits of row `i`. -/
def RowAgrees (π : PA b B) (i : Fin B) (a : Word b) : Prop := ∀ j v, π i j = some v → a j = v

/-- The number of exposed bits of row `i`. -/
def rowCount (π : PA b B) (i : Fin B) : ℕ := (univ.filter fun j => (π i j).isSome).card

/-- The number of exposed bits. -/
def count (π : PA b B) : ℕ := ∑ i, π.rowCount i

end PA

/-- An adaptive exposure strategy: the next address bit to reveal given the
bits revealed so far, or `none` to stop. It never sees the table. -/
abbrev Strategy (b B : ℕ) := PA b B → Option (Fin B × Fin b)

namespace Strategy

variable {b B : ℕ}

/-- One step on the actual assignment `X`: reveal the actual value of the
chosen bit. A stop, or a choice of an exposed bit, changes nothing. -/
def step (S : Strategy b B) (X : Addr b B) (π : PA b B) : PA b B :=
  match S π with
  | some (i, j) => if π i j = none then π.set i j (X i j) else π
  | none => π

/-- The transcript after `n` steps. -/
def run (S : Strategy b B) (X : Addr b B) : ℕ → PA b B
  | 0 => PA.empty
  | n + 1 => S.step X (S.run X n)

/-- The final transcript. Each effective step exposes a new bit, so `B * b`
steps suffice. -/
def leaf (S : Strategy b B) (X : Addr b B) : PA b B := S.run X (B * b)

end Strategy

variable {b B : ℕ}

/-- `X'` agrees with `X` outside the set `F` of free bits. -/
def SameOff (F : Finset (Fin B × Fin b)) (X X' : Addr b B) : Prop :=
  ∀ i j, (i, j) ∉ F → X' i j = X i j

/-- A rule assigning free bits to each assignment is consistent if moving
inside the cube does not change the free set. The cubes then partition the
assignments. -/
def FreeConsistent (free : Addr b B → Finset (Fin B × Fin b)) : Prop :=
  ∀ X X', SameOff (free X) X X' → free X' = free X

open scoped Classical in
/-- The cube of assignments agreeing with `X` outside `F`. -/
noncomputable def cubeOf (F : Finset (Fin B × Fin b)) (X : Addr b B) : Finset (Addr b B) :=
  univ.filter (SameOff F X)

/-- The correlation conditional on the cube, averaged over the table: the mean
over tables `Y` of `|E_{X' in cube} (-1)^{C(Y,X')} ∏ᵢ (-1)^{Y(X'ᵢ)}|`. -/
noncomputable def cubeCorr {d : ℕ} (C : Circuit b B d) (F : Finset (Fin B × Fin b))
    (X : Addr b B) : ℝ :=
  Finset.expect (univ : Finset (Word b → Bool)) fun Y =>
    |Finset.expect (cubeOf F X) fun X' =>
      tableSign (C.eval (Y, X')) * ∏ i, tableSign (Y (X' i))|

/-- The rows having a free bit. -/
def freeRows (F : Finset (Fin B × Fin b)) : Finset (Fin B) := F.image Prod.fst

open scoped Classical in
/-- The law of row `i` on the cube: uniform on the words agreeing with `X i`
outside the free coordinates of that row. -/
noncomputable def rowLaw (F : Finset (Fin B × Fin b)) (X : Addr b B) (i : Fin B) (a : Word b) : ℝ :=
  if ∀ j, (i, j) ∉ F → a j = X i j then
    ((2 : ℝ) ^ (univ.filter fun j => (i, j) ∈ F).card)⁻¹ else 0

/-- Overwrite the non-free coordinates of the free rows by those of `X`, and
use `X` on the other rows. This maps every tuple of words on the free rows
into the cube. -/
def cubeProj (F : Finset (Fin B × Fin b)) (X : Addr b B) (x : {i // i ∈ freeRows F} → Word b) :
    Addr b B :=
  fun i j => if h : i ∈ freeRows F then (if (i, j) ∈ F then x ⟨i, h⟩ j else X i j) else X i j

end SelectiveLookup
