module

public import Mathlib

@[expose] public section

/-!
The circuit model of the section "Model and results".

* bottom layer: AND or OR gates of arbitrary fan-in on literals;
* middle layer: `MOD 3` gates, each an arbitrary predicate of an affine form over `ZMod 3`
  in bottom outputs and input bits;
* output: an arbitrary table of `b` scores modulo two and `s` scores modulo three, each an
  affine form in middle outputs, bottom outputs and input bits.

Constants, complemented signals and repetitions are absorbed in offsets and coefficients.
Gates are counted by the index types `Γ` (bottom) and `I` (middle).
-/

namespace VectorScores

/-- A Boolean signal as an element of a (semi)ring. -/
def bitv {R : Type*} [Zero R] [One R] (b : Bool) : R := if b then 1 else 0

/-- A bottom gate: an AND or an OR of literals `(v, s)`, the literal being true when `x v = s`. -/
structure BGate (V : Type) where
  isOr : Bool
  lits : Finset (V × Bool)

def BGate.eval {V : Type} (g : BGate V) (x : V → Bool) : Bool :=
  if g.isOr then decide (∃ p ∈ g.lits, x p.1 = p.2) else decide (∀ p ∈ g.lits, x p.1 = p.2)

/-- A representation: inputs `V`, bottom gates `Γ`, middle gates `I`, binary scores `B`,
ternary scores `D`. -/
structure Rep (V Γ I B D : Type) where
  bottom : Γ → BGate V
  midBot : I → Γ → ZMod 3
  midIn : I → V → ZMod 3
  midOff : I → ZMod 3
  midAcc : I → ZMod 3 → Bool
  binMid : B → I → ZMod 2
  binBot : B → Γ → ZMod 2
  binIn : B → V → ZMod 2
  binOff : B → ZMod 2
  terMid : D → I → ZMod 3
  terBot : D → Γ → ZMod 3
  terIn : D → V → ZMod 3
  terOff : D → ZMod 3
  table : (B → ZMod 2) → (D → ZMod 3) → Bool

namespace Rep

variable {V Γ I B D : Type} [Fintype V] [Fintype Γ] [Fintype I] (R : Rep V Γ I B D)

def bot (g : Γ) (x : V → Bool) : Bool := (R.bottom g).eval x

/-- The affine form read by a middle gate. -/
def midArg (i : I) (x : V → Bool) : ZMod 3 :=
  R.midOff i + ∑ g, R.midBot i g * bitv (R.bot g x) + ∑ v, R.midIn i v * bitv (x v)

def mid (i : I) (x : V → Bool) : Bool := R.midAcc i (R.midArg i x)

def binScore (b : B) (x : V → Bool) : ZMod 2 :=
  R.binOff b + ∑ i, R.binMid b i * bitv (R.mid i x) + ∑ g, R.binBot b g * bitv (R.bot g x) +
    ∑ v, R.binIn b v * bitv (x v)

def terScore (d : D) (x : V → Bool) : ZMod 3 :=
  R.terOff d + ∑ i, R.terMid d i * bitv (R.mid i x) + ∑ g, R.terBot d g * bitv (R.bot g x) +
    ∑ v, R.terIn d v * bitv (x v)

def eval (x : V → Bool) : Bool := R.table (fun b => R.binScore b x) (fun d => R.terScore d x)

/-- Middle gates with nonzero coefficient in binary score `b` (the paper's `S_i`, and
`S_o` when there is one binary score). -/
def oddMid (b : B) : Finset I := Finset.univ.filter fun i => R.binMid b i ≠ 0

open scoped Classical in
/-- Middle gates with nonzero binary coefficient vector (the paper's `S_∪`). -/
noncomputable def unionMid : Finset I := Finset.univ.filter fun i => (fun b => R.binMid b i) ≠ 0

end Rep

/-- One weighted `MOD 6` output over `MOD 3` gates over AND/OR gates (Corollary 2). -/
structure Rep6 (V Γ I : Type) where
  bottom : Γ → BGate V
  midBot : I → Γ → ZMod 3
  midIn : I → V → ZMod 3
  midOff : I → ZMod 3
  midAcc : I → ZMod 3 → Bool
  outMid : I → ZMod 6
  outBot : Γ → ZMod 6
  outIn : V → ZMod 6
  outOff : ZMod 6
  acc : ZMod 6 → Bool

namespace Rep6

variable {V Γ I : Type} [Fintype V] [Fintype Γ] [Fintype I] (R : Rep6 V Γ I)

def bot (g : Γ) (x : V → Bool) : Bool := (R.bottom g).eval x

def midArg (i : I) (x : V → Bool) : ZMod 3 :=
  R.midOff i + ∑ g, R.midBot i g * bitv (R.bot g x) + ∑ v, R.midIn i v * bitv (x v)

def mid (i : I) (x : V → Bool) : Bool := R.midAcc i (R.midArg i x)

def outArg (x : V → Bool) : ZMod 6 :=
  R.outOff + ∑ i, R.outMid i * bitv (R.mid i x) + ∑ g, R.outBot g * bitv (R.bot g x) +
    ∑ v, R.outIn v * bitv (x v)

def eval (x : V → Bool) : Bool := R.acc (R.outArg x)

end Rep6

end VectorScores
