module

public import Wires

/-!
# Non-adaptive pins and marks: shared definitions

The restriction used for depth five, following the section "Simultaneous
pruning" of the paper. Flags `φ` (one fair bit per address bit) say which
address bits stay free after the first pins; the other bits are revealed.
A free bit is marked when the surviving occurrences through it have price at
least one; marked bits are revealed too. Rows are sampled independently, and a
sampled row is kept when it has enough free bits and few marks.
-/

@[expose] public section

namespace SelectiveLookup

open Finset

variable {b B d r : ℕ} {J : Type*} [Fintype J]

/-- First pins: the bit `(i, j)` stays free when `φ i j` is true and is revealed otherwise. -/
def pinPA (φ X : Addr b B) : PA b B := fun i j => if φ i j = true then none else some (X i j)

open scoped Classical in
/-- The marked bits: free bits whose surviving incident price is at least one. -/
noncomputable def marks (kills : J → Fin B → Fin b → Bool → Prop) (price : J → ℝ)
    (φ X : Addr b B) : Finset (Fin B × Fin b) :=
  univ.filter fun ij => φ ij.1 ij.2 = true ∧ 1 ≤ load kills price (pinPA φ X) ij.1 ij.2

open scoped Classical in
/-- Second pins: the marked bits are revealed too. -/
noncomputable def markPA (kills : J → Fin B → Fin b → Bool → Prop) (price : J → ℝ)
    (φ X : Addr b B) : PA b B :=
  fun i j => if φ i j = true ∧ (i, j) ∉ marks kills price φ X then none else some (X i j)

/-- The number of free bits of row `i` after the first pins. -/
def flagFree (φ : Addr b B) (i : Fin B) : ℕ := (univ.filter fun j => φ i j = true).card

open scoped Classical in
/-- The number of marked bits of row `i`. -/
noncomputable def rowMarks (kills : J → Fin B → Fin b → Bool → Prop) (price : J → ℝ)
    (φ X : Addr b B) (i : Fin B) : ℕ :=
  (univ.filter fun j => (i, j) ∈ marks kills price φ X).card

open scoped Classical in
/-- The kept rows: sampled, with at least `v` free bits after the first pins,
of which at most `v - u` are marked. -/
noncomputable def keptRows (kills : J → Fin B → Fin b → Bool → Prop) (price : J → ℝ)
    (u v : ℕ) (ω : Sel r B) (φ X : Addr b B) : Finset (Fin B) :=
  (selRows ω).filter fun i => v ≤ flagFree φ i ∧ rowMarks kills price φ X i + u ≤ v

/-- The final free bits: the unmarked free bits of the kept rows. -/
noncomputable def freeOf5 (kills : J → Fin B → Fin b → Bool → Prop) (price : J → ℝ)
    (u v : ℕ) (ω : Sel r B) (φ X : Addr b B) : Finset (Fin B × Fin b) :=
  freeBits (markPA kills price φ X) (keptRows kills price u v ω φ X)

/-- The set of bits left free by the flags. -/
def flagBits (φ : Addr b B) : Finset (Fin B × Fin b) := univ.filter fun ij => φ ij.1 ij.2 = true

/-- Depth-five hubs: the gates of layers 1 and 2 with at least `hi` wires to
later layers other than the output. -/
def Hub5 (C : Circuit b B d) (hi : ℕ) : ℕ → Finset ℕ :=
  fun j => if j = 1 ∨ j = 2 then (range (C.width j)).filter fun g => hi ≤ degTo C j g else ∅

open scoped Classical in
/-- The number of wires from medium gates of layer 2 to layer 3. -/
noncomputable def medOut (C : Circuit b B d) (lo hi : ℕ) : ℕ :=
  ∑ g ∈ (range (C.width 2)).filter (fun g => IsMedium C 2 lo hi g), degTo C 2 g

end SelectiveLookup
