module
public import ParityLocal
import all ParityExtend

@[expose] public section
namespace PartialComposition.Secret.Linear.ParityPrice
open Finset LocalRead Signal
open scoped Classical
noncomputable section
variable {N : ℕ}

private theorem point_bit (N : ℕ) (l : List ℕ) (b : Bool) (a i : ℕ) :
    (node N l (point N l) b 0 a).testBit i =
      if i < RecoveryBound.target l then a.testBit i
      else if i = RecoveryBound.target l then b else false := by
  cases l with
  | nil =>
    cases b <;> cases i <;> simp [node, RecoveryBound.target]
    rw [← pow_zero (2 : ℕ), Nat.testBit_two_pow]
    simp
  | cons t l =>
    by_cases e : i = 2*t+23 <;> simp [node, point, first, finish_bit, RecoveryBound.target, e]

/-- With no bits above the target, a syndrome is exactly a reference node.
    The pattern itself is obtained by choosing its rank in that fiber. -/
private theorem next_low (v : Valid N) (l : List ℕ) (z : Group N → Bool)
    (high : ∀ i : Fin (labels N), RecoveryBound.target l < i.val →
      (reader N z).val.testBit i.val = false) :
    Next v l (point N l) ((reader N z).val.testBit (RecoveryBound.target l)) z := by
  have eq : node N l (point N l) ((reader N z).val.testBit (RecoveryBound.target l))
      0 (reader N z).val = (reader N z).val := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [point_bit]
    split
    · rfl
    split
    · subst i; rfl
    by_cases hi : i < labels N
    · exact (high ⟨i,hi⟩ (by dsimp; omega)).symm
    rw [← Nat.mod_eq_of_lt (reader N z).isLt, Nat.testBit_mod_two_pow]
    simp [hi]
  let s := Fin.ofNat (2^labels N) (reader N z).val
  have label : s = reader N z := Fin.ext (Nat.mod_eq_of_lt (reader N z).isLt)
  obtain ⟨r,hr⟩ := (selectPattern (reader N) s (v.count _) v.le).surjective ⟨z,label.symm⟩
  refine ⟨(reader N z).val,r.val,fun j => ?_⟩
  rw [eq]
  simp only [halfBit, Fin.ofNat_val_eq_self]
  exact congrArg (fun w => w.val j) hr.symm

private def productMask {m : ℕ} {K : Type} (T : Finset K) (f : K → Mask m) : Mask m where
  val x := ∏ k ∈ T, (f k).val x
  zero := by simp [Mask.zero]
  add x y := by simp only [Mask.add, prod_mul_distrib]
  trunc x := by simp only [Mask.trunc]

/-- An optimal stopping set admits a character supported inside it. For
    unrestricted patterns, reveal also the syndrome bits above the target;
    the corresponding factors are trivial on every reference node. -/
theorem local_optimum (v : Valid N) (l : List ℕ) (room : inputs N l < 2^labels N) :
    ∃ g : Mask (labels N), readsBit N l g ∧ (active N g).card ≤ Signal.price v l := by
  obtain ⟨J,size,stop⟩ := Signal.optimum v l room
  let t := RecoveryBound.target l
  have ht : t < labels N := by
    by_contra bad
    have low := (node_lt l (point N l) true 0 0).trans room
    have bit := node_bit l (point N l) true 0 0
    rw [← Nat.mod_eq_of_lt low, Nat.testBit_mod_two_pow] at bit
    simp [show ¬RecoveryBound.target l < labels N from bad] at bit
  let K := J ⊕ {i : Fin (labels N) // t < i.val}
  let A (z : Group N → Bool) : K → Bool :=
    Sum.elim (fun j => z j.val) (fun i => (reader N z).val.testBit i.val.val)
  let B (z : Group N → Bool) := (reader N z).val.testBit t
  let zero : Group N → Bool := fun _ => false
  have z0 : (reader N zero).val = 0 := by simpa [zero] using reader_add N zero zero
  have aff : ∀ x y z k, A (fun i => x i ^^ y i ^^ z i) k = (A x k ^^ A y k ^^ A z k) := by
    intro x y z k
    cases k <;> simp only [A, Sum.elim_inl, Sum.elim_inr, reader_add, Nat.testBit_xor]
  have lin : ∀ x y z, B (fun i => x i ^^ y i ^^ z i) = (B x ^^ B y ^^ B z) := by
    intros; simp only [B, reader_add, Nat.testBit_xor]
  have det : ∀ x y, (∀ k ∈ univ, A x k = A y k) → B x = B y := by
    intro x y agree
    let d := fun j => x j ^^ y j
    have high (i : Fin (labels N)) (hi : t < i.val) : (reader N d).val.testBit i.val = false := by
      have eq : (reader N x).val.testBit i.val = (reader N y).val.testBit i.val :=
        agree (.inr ⟨i,hi⟩) (mem_univ _)
      rw [show (reader N d).val = _ from reader_add N x y, Nat.testBit_xor, eq, Bool.xor_self]
    have same (j : Group N) (hj : j ∈ J) : d j = zero j := by
      have eq : x j = y j := agree (.inl ⟨j,hj⟩) (mem_univ _)
      exact (congrArg (· ^^ y j) eq).trans (Bool.xor_self _)
    have eq := stop (point N l) _ _ d zero (next_low v l d high)
      (next_low v l zero (by simp [z0])) same
    rw [show (reader N d).val = _ from reader_add N x y, Nat.testBit_xor, z0,
      Nat.zero_testBit] at eq
    exact (by decide : ∀ a b : Bool, (a ^^ b) = false → a = b) _ _ eq
  obtain ⟨T,_,s,_,rep⟩ := extend_bits A aff univ B lin det
  let f : K → Mask (labels N) := Sum.elim (fun _ => unit _) (fun i => single i.val.val i.val.isLt)
  let h := productMask T f
  have eval (z : Group N → Bool) (hz : ∀ j ∈ J, z j = false) :
      h.val (reader N z).val = s * sgn (B z) := by
    rw [← rep]
    refine prod_congr rfl fun k _ => ?_
    cases k with
    | inl j => simp [f, A, hz _ j.property, unit, sgn]
    | inr i => cases e : (reader N z).val.testBit i.val.val <;> simp [f, A, single, e, sgn]
  have sign : s = -1 := by
    have eq := eval zero (fun _ _ => rfl)
    simp [B, z0, Mask.zero, sgn] at eq
    linarith
  let g := joinMask (single t ht) h
  refine ⟨g, ?_, size ▸ card_le_card ?_⟩
  · intro b a
    have trivial : h.val (node N l (point N l) b 0 a) = 1 := by
      refine prod_eq_one fun k _ => ?_
      cases k with
      | inl j => rfl
      | inr i =>
        have hi : RecoveryBound.target l < i.val.val := i.property
        simp [f, single, point_bit, not_lt.mpr hi.le, ne_of_gt hi]
    change (if (node N l (point N l) b 0 a).testBit t then (-1 : ℝ) else 1) * _ = _
    rw [node_bit, trivial, mul_one]
  · intro j hj
    by_contra off
    let z : Group N → Bool := fun i => decide (i = j)
    have hz (i : Group N) (hi : i ∈ J) : z i = false := by
      simp [z, show i ≠ j from fun e => off (e ▸ hi)]
    have eq := (mem_filter.mp hj).2
    change (if B z then (-1 : ℝ) else 1) * h.val (reader N z).val = -1 at eq
    rw [eval z hz, sign] at eq
    cases e : B z <;> norm_num [sgn,e] at eq

#check local_optimum
#print axioms local_optimum
end
end PartialComposition.Secret.Linear.ParityPrice
