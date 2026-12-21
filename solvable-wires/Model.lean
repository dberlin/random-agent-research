-- Copied from the companion project `depth-three-wires/Model.lean` (same repository).
import Mathlib

/-!
# Depth-three modular circuits on words over a group

The model is deliberately more permissive than the usual one, so that the lower bound is
stronger.  There are bottom gates, middle gates and one top gate.  Wires may skip layers.

* A wire leaving an input position carries an arbitrary function `G → ZMod m` of the single
  letter at that position.
* A wire leaving a bottom or middle gate carries an arbitrary function `ZMod m → ZMod m` of the
  residue (sum modulo `m` of the incoming wire values) of that gate.  The usual nonzero
  `MOD_m` gate is the special case `r ↦ if r = 0 then 0 else 1`; see `Circuit.IsStandard`.
* The output is whether the top residue plus a fixed offset is nonzero, optionally negated.

The size measure is the number of wires, counted with multiplicity.
-/

namespace DepthThree

/-- A circuit of depth at most three over `ZMod m` on `n` letters of `G`. -/
structure Circuit (m n : ℕ) (G : Type) where
  /-- number of bottom gates -/
  nB : ℕ
  /-- number of middle gates -/
  nM : ℕ
  /-- number of wires leaving input positions -/
  nIW : ℕ
  /-- number of wires leaving bottom gates -/
  nBW : ℕ
  /-- number of wires leaving middle gates (all enter the top gate) -/
  nMW : ℕ
  iwSrc : Fin nIW → Fin n
  /-- target of an input wire: a bottom gate, a middle gate, or the top gate -/
  iwDst : Fin nIW → Fin nB ⊕ Fin nM ⊕ Unit
  iwFn : Fin nIW → G → ZMod m
  bwSrc : Fin nBW → Fin nB
  /-- target of a bottom-gate wire: a middle gate or the top gate -/
  bwDst : Fin nBW → Fin nM ⊕ Unit
  bwFn : Fin nBW → ZMod m → ZMod m
  mwSrc : Fin nMW → Fin nM
  mwFn : Fin nMW → ZMod m → ZMod m
  offset : ZMod m
  negate : Bool

namespace Circuit

variable {m n : ℕ} {G : Type} (Γ : Circuit m n G)

/-- Number of wires, with multiplicity. -/
def wires : ℕ := Γ.nIW + Γ.nBW + Γ.nMW

/-- Residue of a bottom gate. -/
def botRes (w : Fin n → G) (j : Fin Γ.nB) : ZMod m :=
  ∑ e : Fin Γ.nIW, if Γ.iwDst e = Sum.inl j then Γ.iwFn e (w (Γ.iwSrc e)) else 0

/-- Residue of a middle gate. -/
def midRes (w : Fin n → G) (v : Fin Γ.nM) : ZMod m :=
  (∑ e : Fin Γ.nIW, if Γ.iwDst e = Sum.inr (Sum.inl v) then Γ.iwFn e (w (Γ.iwSrc e)) else 0) +
    ∑ e : Fin Γ.nBW, if Γ.bwDst e = Sum.inl v then Γ.bwFn e (Γ.botRes w (Γ.bwSrc e)) else 0

/-- Residue of the top gate, including the offset. -/
def topRes (w : Fin n → G) : ZMod m :=
  (∑ e : Fin Γ.nIW,
      if Γ.iwDst e = Sum.inr (Sum.inr ()) then Γ.iwFn e (w (Γ.iwSrc e)) else 0) +
    (∑ e : Fin Γ.nBW,
      if Γ.bwDst e = Sum.inr () then Γ.bwFn e (Γ.botRes w (Γ.bwSrc e)) else 0) +
    (∑ e : Fin Γ.nMW, Γ.mwFn e (Γ.midRes w (Γ.mwSrc e))) + Γ.offset

/-- Output bit. -/
def out (w : Fin n → G) : Bool := xor Γ.negate (decide (Γ.topRes w ≠ 0))

/-- The circuit computes the predicate `f` of the ordered product of its input word. -/
def Computes [Group G] (f : G → Bool) : Prop :=
  ∀ w : Fin n → G, Γ.out w = f (List.ofFn w).prod

/-- The usual model: every gate is a nonzero `MOD_m` gate and input wires carry `0/1` values. -/
def IsStandard : Prop :=
  (∀ e r, Γ.bwFn e r = if r = 0 then 0 else 1) ∧
  (∀ e r, Γ.mwFn e r = if r = 0 then 0 else 1) ∧
  (∀ e g, Γ.iwFn e g = 0 ∨ Γ.iwFn e g = 1)

end Circuit

end DepthThree
