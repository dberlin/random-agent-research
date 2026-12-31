module

public import WorstLabels
import all ParityOptimum

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.Worst
open LocalRead Signal ParityPrice RecoveryBound
variable {N : ℕ} {l : List ℕ}

abbrev Room (N : ℕ) (l : List ℕ) := inputs N l < 2^labels N

def targetIndex (r : Room N l) : Fin (labels N) := ⟨target l,by
  by_contra! h
  have x := node_bit l (point N l) true 0 0
  have y := (node_lt l (point N l) true 0 0).trans r
  rw [Nat.testBit_lt_two_pow (y.trans_le (Nat.pow_le_pow_right (by decide) h))] at x
  contradiction⟩

/-- Difference of two physical labels at one place. Group bits cancel. -/
def diff (N : ℕ) (l : List ℕ) (b c : Bool) (a : ℕ) := node N l (point N l) b c.toNat a

lemma diff_lt (r : Room N l) (b c : Bool) (a : ℕ) : diff N l b c a < 2^labels N :=
  (node_lt l _ _ _ _).trans r

lemma diff_zero (N : ℕ) (l : List ℕ) : diff N l false false 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  change (node N l (point N l) false 0 0).testBit i = _
  simp [point_bit]

lemma diff_signal (r : Room N l) (b : Bool) (a : ℕ) :
    encode N (diff N l b false a) (targetIndex r) = b := by
  rw [encode_bit _ (diff_lt r _ _ _)]
  change ((node N l (point N l) b 0 a).testBit (target l) ^^
    (node N l (point N l) b 0 a).testBit (target l+bits N+1)) = _
  rw [node_bit,point_bit,ite_eq_right (by omega),ite_eq_right (by omega),Bool.xor_false]

lemma diff_tied (r : Room N l) (wide : 2 ≤ l.length) :
    encode N (diff N l true true 0) (targetIndex r) = false := by
  rw [encode_bit _ (diff_lt r _ _ _)]
  cases l with
  | nil => simp at wide
  | cons t l =>
    have pos : 0 < weightBits (bits N) l := by
      cases l with
      | nil => simp at wide
      | cons a l => simp only [weightBits]; omega
    change ((node N (t::l) (point N (t::l)) true 1 0).testBit (target (t::l)) ^^
      (node N (t::l) (point N (t::l)) true 1 0).testBit (2*t+23+bits N+1)) = _
    rw [node_bit,node,finish_bit,show 2*t+23+bits N+1 = 2*t+24+bits N by omega,
      ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_left (by omega),Nat.sub_self]
    rfl

lemma clear_other (r : Room N l) (i : Fin (labels N)) (ne : i ≠ targetIndex r) :
    ∃ a, encode N (diff N l true false a) i = false := by
  have ni : i.val ≠ target l := fun h => ne (Fin.ext h)
  let u := i.val + bits N + 1
  have step : i.val < u := by unfold u; omega
  let a := if u = target l then (2:ℕ)^i.val else 0
  refine ⟨a,?_⟩
  rw [encode_bit _ (diff_lt r _ _ _)]
  change ((node N l (point N l) true 0 a).testBit i.val ^^
    (node N l (point N l) true 0 a).testBit u) = false
  rw [point_bit,point_bit]
  by_cases e : u = target l
  · have lt := step.trans_eq e
    simp [a,e,lt]
  simp [a,e,ni]

end PartialComposition.Secret.Linear.Worst
