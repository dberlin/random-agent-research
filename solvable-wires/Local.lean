-- Copied from the companion project `depth-three-wires/Local.lean` (same repository).
import Mathlib
import Model

/-!
# Depth-three modular circuits with arbitrary input wires

`GCircuit m Ω` is the model of `Model.lean` with one change: a wire leaving the input carries an
arbitrary function `Ω → ZMod m` of the whole input `ω : Ω`.  When `Ω = ι → Σ` (words indexed by
positions `ι`), the predicate `GCircuit.Local d` says that every input wire depends on at most
`d` positions; such a wire is an arbitrary table on `d` letters and is counted as one wire.

* Wires leaving a bottom or middle gate carry an arbitrary function `ZMod m → ZMod m` of the
  residue of that gate; wires may skip layers.
* The output is whether the top residue plus a fixed offset is nonzero, optionally negated.
* The size is the number of wires, with multiplicity.

A `Circuit m n G` of `Model.lean` is the special case `Local 1` (`Circuit.toG`).
-/

namespace DepthThree

/-- A circuit of depth at most three over `ZMod m` on inputs from `Ω`, whose input wires carry
arbitrary functions of the input. -/
structure GCircuit (m : ℕ) (Ω : Type) where
  /-- number of bottom gates -/
  nB : ℕ
  /-- number of middle gates -/
  nM : ℕ
  /-- number of wires leaving the input -/
  nIW : ℕ
  /-- number of wires leaving bottom gates -/
  nBW : ℕ
  /-- number of wires leaving middle gates (all enter the top gate) -/
  nMW : ℕ
  /-- target of an input wire: a bottom gate, a middle gate, or the top gate -/
  iwDst : Fin nIW → Fin nB ⊕ Fin nM ⊕ Unit
  /-- the value carried by an input wire -/
  iwFn : Fin nIW → Ω → ZMod m
  bwSrc : Fin nBW → Fin nB
  /-- target of a bottom-gate wire: a middle gate or the top gate -/
  bwDst : Fin nBW → Fin nM ⊕ Unit
  bwFn : Fin nBW → ZMod m → ZMod m
  mwSrc : Fin nMW → Fin nM
  mwFn : Fin nMW → ZMod m → ZMod m
  offset : ZMod m
  negate : Bool

namespace GCircuit

variable {m : ℕ} {Ω : Type} (Γ : GCircuit m Ω)

/-- Number of wires, with multiplicity. -/
def wires : ℕ := Γ.nIW + Γ.nBW + Γ.nMW

/-- Residue of a bottom gate. -/
def botRes (ω : Ω) (j : Fin Γ.nB) : ZMod m :=
  ∑ e : Fin Γ.nIW, if Γ.iwDst e = Sum.inl j then Γ.iwFn e ω else 0

/-- Residue of a middle gate. -/
def midRes (ω : Ω) (v : Fin Γ.nM) : ZMod m :=
  (∑ e : Fin Γ.nIW, if Γ.iwDst e = Sum.inr (Sum.inl v) then Γ.iwFn e ω else 0) +
    ∑ e : Fin Γ.nBW, if Γ.bwDst e = Sum.inl v then Γ.bwFn e (Γ.botRes ω (Γ.bwSrc e)) else 0

/-- The part of the top residue that does not come from middle gates, including the offset. -/
def topLow (ω : Ω) : ZMod m :=
  (∑ e : Fin Γ.nIW, if Γ.iwDst e = Sum.inr (Sum.inr ()) then Γ.iwFn e ω else 0) +
    (∑ e : Fin Γ.nBW,
      if Γ.bwDst e = Sum.inr () then Γ.bwFn e (Γ.botRes ω (Γ.bwSrc e)) else 0) + Γ.offset

/-- Residue of the top gate, including the offset. -/
def topRes (ω : Ω) : ZMod m :=
  Γ.topLow ω + ∑ e : Fin Γ.nMW, Γ.mwFn e (Γ.midRes ω (Γ.mwSrc e))

/-- Output bit. -/
def out (ω : Ω) : Bool := xor Γ.negate (decide (Γ.topRes ω ≠ 0))

/-- Every input wire depends on at most `d` positions of the input word. -/
def Local {ι S : Type} (Γ : GCircuit m (ι → S)) (d : ℕ) : Prop :=
  ∀ e : Fin Γ.nIW, ∃ P : Finset ι, P.card ≤ d ∧
    ∀ w w' : ι → S, (∀ p ∈ P, w p = w' p) → Γ.iwFn e w = Γ.iwFn e w'

/-- Precompose the input with a map `Φ : Ω' → Ω`. -/
def comap {Ω' : Type} (Φ : Ω' → Ω) : GCircuit m Ω' where
  nB := Γ.nB
  nM := Γ.nM
  nIW := Γ.nIW
  nBW := Γ.nBW
  nMW := Γ.nMW
  iwDst := Γ.iwDst
  iwFn := fun e ω => Γ.iwFn e (Φ ω)
  bwSrc := Γ.bwSrc
  bwDst := Γ.bwDst
  bwFn := Γ.bwFn
  mwSrc := Γ.mwSrc
  mwFn := Γ.mwFn
  offset := Γ.offset
  negate := Γ.negate

@[simp] theorem comap_wires {Ω' : Type} (Φ : Ω' → Ω) : (Γ.comap Φ).wires = Γ.wires := rfl

@[simp] theorem comap_out {Ω' : Type} (Φ : Ω' → Ω) (ω : Ω') :
    (Γ.comap Φ).out ω = Γ.out (Φ ω) := rfl

/-- Precomposition with a map each of whose output positions depends on at most one input
position keeps the input wires local. -/
theorem comap_local_of {ι ι' S S' : Type} (Γ : GCircuit m (ι → S)) {d : ℕ} (hΓ : Γ.Local d)
    (Φ : (ι' → S') → ι → S) (σ : ι → Option ι')
    (hΦ : ∀ p w w', (∀ p', σ p = some p' → w p' = w' p') → Φ w p = Φ w' p) :
    (Γ.comap Φ).Local d := by
  classical
  intro e
  obtain ⟨P, hP, hdep⟩ := hΓ e
  refine ⟨P.biUnion (fun p => (σ p).toFinset), ?_, fun w w' hww => hdep _ _ (fun p hp => ?_)⟩
  · refine (Finset.card_biUnion_le).trans ?_
    calc ∑ p ∈ P, ((σ p).toFinset).card ≤ ∑ _p ∈ P, 1 :=
          Finset.sum_le_sum (fun p _ => by
            rw [Option.card_toFinset]
            cases σ p <;> simp)
      _ = P.card := by simp
      _ ≤ d := hP
  · refine hΦ p w w' (fun p' hp' => hww p' ?_)
    refine Finset.mem_biUnion.2 ⟨p, hp, ?_⟩
    rw [Option.mem_toFinset, Option.mem_def]
    exact hp'

/-- Precomposition with a positionwise map keeps the input wires local. -/
theorem comap_local {ι S S' : Type} (Γ : GCircuit m (ι → S)) {d : ℕ} (hΓ : Γ.Local d)
    (ψ : ι → S' → S) : (Γ.comap (fun (w : ι → S') p => ψ p (w p))).Local d :=
  comap_local_of Γ hΓ _ (fun p => some p) (fun p w w' h => by
    show ψ p (w p) = ψ p (w' p)
    rw [h p rfl])

end GCircuit

/-- A circuit of `Model.lean`, seen as a circuit with arbitrary input wires. -/
def Circuit.toG {m n : ℕ} {G : Type} (Γ : Circuit m n G) : GCircuit m (Fin n → G) where
  nB := Γ.nB
  nM := Γ.nM
  nIW := Γ.nIW
  nBW := Γ.nBW
  nMW := Γ.nMW
  iwDst := Γ.iwDst
  iwFn := fun e w => Γ.iwFn e (w (Γ.iwSrc e))
  bwSrc := Γ.bwSrc
  bwDst := Γ.bwDst
  bwFn := Γ.bwFn
  mwSrc := Γ.mwSrc
  mwFn := Γ.mwFn
  offset := Γ.offset
  negate := Γ.negate

theorem Circuit.toG_wires {m n : ℕ} {G : Type} (Γ : Circuit m n G) : Γ.toG.wires = Γ.wires := rfl

theorem Circuit.toG_topRes {m n : ℕ} {G : Type} (Γ : Circuit m n G) (w : Fin n → G) :
    Γ.toG.topRes w = Γ.topRes w := by
  show ((∑ e : Fin Γ.nIW,
      if Γ.iwDst e = Sum.inr (Sum.inr ()) then Γ.iwFn e (w (Γ.iwSrc e)) else 0) +
    (∑ e : Fin Γ.nBW,
      if Γ.bwDst e = Sum.inr () then Γ.bwFn e (Γ.botRes w (Γ.bwSrc e)) else 0) + Γ.offset) +
    ∑ e : Fin Γ.nMW, Γ.mwFn e (Γ.midRes w (Γ.mwSrc e)) = _
  unfold Circuit.topRes
  ring

theorem Circuit.toG_out {m n : ℕ} {G : Type} (Γ : Circuit m n G) (w : Fin n → G) :
    Γ.toG.out w = Γ.out w := by
  unfold GCircuit.out Circuit.out
  rw [Circuit.toG_topRes]
  rfl

theorem Circuit.toG_local {m n : ℕ} {G : Type} (Γ : Circuit m n G) : Γ.toG.Local 1 := by
  intro e
  exact ⟨{Γ.iwSrc e}, by simp, fun w w' h => by
    show Γ.iwFn e (w (Γ.iwSrc e)) = Γ.iwFn e (w' (Γ.iwSrc e))
    rw [h _ (Finset.mem_singleton_self _)]⟩

end DepthThree
