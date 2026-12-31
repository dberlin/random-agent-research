module

public import BasisTree
import all SignalShift
import all ParityOptimum

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.RowBasis.Rows
open LocalRead Signal ParityPrice RecoveryBound
variable {N : ℕ} {v : Valid N} (R : Rows v)

private lemma zero_base (l : List ℕ) : node N l (point N l) false 0 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp [point_bit]

private lemma relative (l : List ℕ) (p : Place N l) (b : Bool) (a : ℕ) :
    node N l p b 0 a ^^^ node N l p false 0 0 = node N l (point N l) b 0 a := by
  rw [node_xor l p (point N l) b false 0 0,zero_base,Nat.xor_zero]

private lemma translate (l : List ℕ) (p : Place N l) (b c : Bool) (a : ℕ) :
    node N l (point N l) b 0 a ^^^ node N l p c 0 0 = node N l p (b ^^ c) 0 a := by
  have h : node N l (point N l) b 0 a ^^^ node N l (point N l) c 0 0 =
      node N l (point N l) (b ^^ c) 0 a := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor,point_bit,point_bit,point_bit]
    split
    · simp
    split <;> rfl
  rw [← relative l p c 0] at h
  rw [← relative l p (b ^^ c) a] at h
  rw [← Nat.xor_assoc] at h
  simpa only [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] using
    congrArg (fun z => z ^^^ node N l p false 0 0) h

/-- Offset correcting the fixed group field and the inherited signal shift.
    It is independent of the live history, including the root color. -/
def offset (l : List ℕ) (p : Place N l) (c : Bool) :=
  node N l p false 0 0 ^^^ R.restore (node N l p c 0 0)

lemma transport {l : List ℕ} (room : inputs N l < 2^labels N) (p : Place N l) (b c : Bool) (a : ℕ) :
    ∃ d, R.restore (node N l p (b ^^ c) 0 d) = node N l p b 0 a ^^^ R.offset l p c := by
  let x := node N l (point N l) b 0 a
  let y := node N l p c 0 0
  have hx := (node_lt l (point N l) b 0 a).trans room
  have hy : y < 2^labels N := (node_lt l p c 0 0).trans room
  have small := R.low_image (point_low N l b a)
  have bit : (R.mix x).val.testBit (target l) = b :=
    (R.triangular (index_lt room) (point_low N l b a)).trans (node_bit l (point N l) b 0 a)
  have coord : node N l (point N l) b 0 (R.mix x).val = (R.mix x).val := by
    have e := layout N l small
    rw [show (R.mix (node N l (point N l) b 0 a)).val.testBit (target l) = b from bit] at e
    exact e
  have inv : R.restore y < 2^labels N := Fin.isLt _
  refine ⟨(R.mix x).val,?_⟩
  rw [offset,← Nat.xor_assoc,relative,← translate l p b c,coord]
  have e : (R.mix (x ^^^ R.restore y)).val = (R.mix x).val ^^^ y := by
    rw [R.linear,R.mix_restore y hy]
  exact (congrArg R.restore e.symm).trans (R.restore_mix _ (Nat.xor_lt_two_pow hx inv))

end PartialComposition.Secret.Linear.RowBasis.Rows
