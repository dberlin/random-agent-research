module

public import ForcedOdd
public import HardLadder

@[expose] public section
noncomputable section
namespace Multi.Hard.Path
open Multi.TM Multi.ParityEdges Classical

variable {X : Type} {m : X → ℕ} {Γ : X → Store} {f g : X → Bool}
    {j a b : X → ℕ} {s : ∀ z, State (dyadic (j z)).b}

private theorem Bit.andBit (hf : Bit m Γ f) (hg : Bit m Γ g) :
    Bit m Γ (fun z => f z && g z) := by
  refine (hf.pick hg (.const false)).congr ?_
  intro z; cases f z <;> rfl

private theorem Bit.orBit (hf : Bit m Γ f) (hg : Bit m Γ g) :
    Bit m Γ (fun z => f z || g z) := by
  refine (hf.pick (.const true) hg).congr ?_
  intro z; cases f z <;> rfl

private theorem Bit.invert (hf : Bit m Γ f) : Bit m Γ (fun z => !(f z)) := by
  refine (hf.pick (.const false) (.const true)).congr ?_
  intro z; cases f z <;> rfl

private theorem Bit.same (hf : Bit m Γ f) (hg : Bit m Γ g) :
    Bit m Γ (fun z => f z == g z) := by
  refine (hf.pick hg hg.invert).congr ?_
  intro z; cases f z <;> cases g z <;> rfl

private theorem decided {p : Prop} [Decidable p] : decide p = true ↔ p :=
  ⟨of_decide_eq_true, decide_eq_true⟩

private theorem rejected {p : Prop} [Decidable p] : decide p = false ↔ ¬p := by
  simp

private theorem inverted (v : Bool) : (!v) = true ↔ v = false := by
  cases v <;> decide

private theorem stepBit (size : U m Γ (fun z => (dyadic (j z)).b))
    (pins : Stored m Γ s) (ha : U m Γ a) (hb : U m Γ b) :
    Bit m Γ (fun z => decide (forward (dyadic (j z)) (oddCompletion (s z).1) (a z) (b z))) := by
  have i := ha.op (U.const 2) .div
  have k := hb.op (U.const 2) .div
  have next := Bit.eq k ((i.op (U.const 1) .add).op size .mod)
  have side := Bit.eq (hb.op (U.const 2) .mod) (ha.op (U.const 2) .mod)
  have odd := pins.oddBit size (i.op size .mod) (fun z => Nat.mod_lt _ (dyadic (j z)).b_pos)
  refine (next.andBit (side.same odd.invert)).congr ?_
  intro z
  apply Bool.eq_iff_iff.mpr
  refine Iff.trans ?_ decided.symm
  unfold forward
  rw [Bool.and_eq_true,beq_iff_eq]
  refine and_congr decided ?_
  rw [Bool.eq_iff_iff]
  exact iff_congr decided (inverted _)

private theorem adjacencyBit (size : U m Γ (fun z => (dyadic (j z)).b))
    (pins : Stored m Γ s) (ha : U m Γ a) (hb : U m Γ b) :
    Bit m Γ (fun z => decide (entry (dyadic (j z)) (oddCompletion (s z).1) (a z) (b z))) := by
  have same := Bit.eq (ha.op (U.const 2) .div) (hb.op (U.const 2) .div)
  have low := Bit.eq (ha.op (U.const 2) .mod) (hb.op (U.const 2) .mod)
  refine ((same.andBit low.invert).orBit ((stepBit size pins ha hb).orBit
    (stepBit size pins hb ha))).congr ?_
  intro z
  apply Bool.eq_iff_iff.mpr
  refine Iff.trans ?_ decided.symm
  unfold entry
  rw [Bool.or_eq_true,Bool.and_eq_true,inverted,Bool.or_eq_true]
  exact or_congr (and_congr decided rejected) (or_congr decided decided)

/-- The output layout is exactly the same adjacency order as for common
    budgets. Every switch read now comes from the computed completion. -/
theorem forcedMatrix (size : U m Γ (fun z => (dyadic (j z)).b))
    (hn : U m Γ (fun z => (dyadic (j z)).n)) (pins : Stored m Γ s) :
    C m Γ (fun z => adjacency (j z) (oddCompletion (s z).1)) := by
  let func := fun z i => decide (entry (dyadic (j z)) (oddCompletion (s z).1)
    (i / (dyadic (j z)).n) (i % (dyadic (j z)).n))
  refine (prefixBits (hn.op hn .mul) C.nil func ?_).congr ?_
  · intro Y d Δ r i _ lift idx
    exact adjacencyBit (j := fun y => j (r y)) (lift.word size) (pins.lift lift)
      (idx.op (lift.word hn) .div) (idx.op (lift.word hn) .mod)
  · intro z; exact List.append_nil _

end Multi.Hard.Path
