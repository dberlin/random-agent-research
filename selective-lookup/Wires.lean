module

public import CubeCount
public import ExposureTails

/-!
# Bottom wires, prices and live gates: shared definitions

Definitions used by the assembly of Theorem 1. A bottom wire ("occurrence" in
the paper) is a pin of a higher gate that is a wire from a layer-0 gate.
-/

@[expose] public section

namespace SelectiveLookup

open Finset

variable {b B d : ℕ}

/-- The source of a pin, if it is a wire from layer 0. -/
def pinSrc0 : Pin → Option ℕ
  | .wire 0 s _ => some s
  | _ => none

/-- A pin position of the circuit: layer, gate, position in the pin list. -/
abbrev PinIx (C : Circuit b B d) :=
  Σ (j : Fin d) (i : Fin (C.width j)), Fin (C.upper j i).pins.length

/-- The pin at a position. -/
def PinIx.pin {C : Circuit b B d} (e : PinIx C) : Pin := (C.upper e.1 e.2.1).pins.get e.2.2

/-- The layer-0 source of a pin of a higher layer: `some s` exactly for the
bottom wires. Positions in layer 0 are not pins of higher gates. -/
def PinIx.src {C : Circuit b B d} (e : PinIx C) : Option ℕ :=
  if 1 ≤ (e.1 : ℕ) then pinSrc0 e.pin else none

/-- Setting address bit `(i, j)` to `v` decides the layer-1 gate: it falsifies
a literal of an AND, or satisfies a literal of an OR. A literal `(x, neg)` is
true when the value of `x` differs from `neg`. -/
def gateKills (G : BottomGate b B) (i : Fin B) (j : Fin b) (v : Bool) : Prop :=
  ∃ neg, (Var.addr i j, neg) ∈ G.lits ∧ (if G.isAnd then v = neg else v ≠ neg)

/-- Setting the bit decides the source gate of the bottom wire `e`. -/
def wireKills (C : Circuit b B d) (e : PinIx C) (i : Fin B) (j : Fin b) (v : Bool) : Prop :=
  ∃ s, e.src = some s ∧ gateKills (C.bottom s) i j v

/-- The free bits: the unexposed bits of the rows in `R`. -/
def freeBits (π : PA b B) (R : Finset (Fin B)) : Finset (Fin B × Fin b) :=
  univ.filter fun ij => ij.1 ∈ R ∧ π ij.1 ij.2 = none

open scoped Classical in
/-- The live layer-0 gates: used by some bottom wire, not decided by the
exposed bits, and reading at least one free bit. -/
noncomputable def liveGates (C : Circuit b B d) (π : PA b B) (R : Finset (Fin B)) : Finset ℕ :=
  (range (C.width 0)).filter fun s =>
    (∃ e : PinIx C, e.src = some s) ∧
    (∀ i j v, π i j = some v → ¬ gateKills (C.bottom s) i j v) ∧
    ∃ ij ∈ freeBits π R, ∃ v, gateKills (C.bottom s) ij.1 ij.2 v

/-- The number of wires from gate `g` of layer `l` into later layers other
than the output layer, with multiplicity. -/
def degTo (C : Circuit b B d) (l g : ℕ) : ℕ :=
  ∑ j ∈ Ico (l + 1) (d - 1), ∑ i ∈ range (C.width j),
    ((C.upper j i).pins.filter fun p =>
      match p with
      | .wire l' g' _ => l' == l && g' == g
      | .const _ => false).length

/-- A gate of layer `l` is medium for the band `[lo, hi)`. -/
def IsMedium (C : Circuit b B d) (l lo hi g : ℕ) : Prop := lo ≤ degTo C l g ∧ degTo C l g < hi

open scoped Classical in
/-- Depth-four prices: a bottom wire into a medium gate of layer 1 costs one,
every other bottom wire costs `1 / b ^ 2`; other pins cost nothing. -/
noncomputable def price4 (C : Circuit b B d) (lo hi : ℕ) (e : PinIx C) : ℝ :=
  match e.src with
  | none => 0
  | some _ => if (e.1 : ℕ) = 1 ∧ IsMedium C 1 lo hi e.2.1 then 1 else 1 / (b : ℝ) ^ 2

open scoped Classical in
/-- The number of bottom wires into medium gates of layer 1. -/
noncomputable def medWires (C : Circuit b B d) (lo hi : ℕ) : ℕ :=
  (univ.filter fun e : PinIx C => e.src ≠ none ∧ (e.1 : ℕ) = 1 ∧ IsMedium C 1 lo hi e.2.1).card

/-- Depth-four hubs: the gates of layer 1 with at least `hi` wires to layer 2. -/
def Hub4 (C : Circuit b B d) (hi : ℕ) : ℕ → Finset ℕ :=
  fun j => if j = 1 then (range (C.width 1)).filter fun g => hi ≤ degTo C 1 g else ∅

end SelectiveLookup
