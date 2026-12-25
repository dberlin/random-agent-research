module
public import ParityStage
import all ParityExtend
import all ParityOptimum

@[expose] public section
namespace PartialComposition.Secret.Linear.ParityPrice
open Finset LocalRead
open scoped Classical
noncomputable section
variable {N : ℕ}

/-- If the other observed columns and the high syndrome bits determine j,
    a character of the high bits agrees with j off the other observations. -/
private theorem forced_column (S : Finset (Group N)) (j : Group N)
    (blocked : ¬ ∃ z : Group N → Bool, (reader N z).val < 2 ∧
      ∀ i ∈ S, z i = decide (i = j)) :
    ∃ h : Mask (labels N), h.val 1 = 1 ∧ h.val (column N j) = -1 ∧
      active N h ⊆ insert j S := by
  let J := S.erase j
  let K := J ⊕ {i : Fin (labels N) // 0 < i.val}
  let A (z : Group N → Bool) : K → Bool :=
    Sum.elim (fun i => z i.val) (fun i => (reader N z).val.testBit i.val.val)
  have aff : ∀ x y z k, A (fun i => x i ^^ y i ^^ z i) k = (A x k ^^ A y k ^^ A z k) := by
    intro x y z k
    cases k <;> simp only [A, Sum.elim_inl, Sum.elim_inr, reader_add, Nat.testBit_xor]
  have det : ∀ x y, (∀ k ∈ univ, A x k = A y k) → x j = y j := by
    intro x y agree
    by_contra diff
    let d := fun i => x i ^^ y i
    apply blocked
    refine ⟨d, ?_, ?_⟩
    · have low : (reader N d).val % 2^1 = (reader N d).val := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_mod_two_pow]
        by_cases hi : i < 1
        · simp [hi]
        simp only [hi, decide_false, Bool.false_and]
        by_cases fit : i < labels N
        · have eq : (reader N x).val.testBit i = (reader N y).val.testBit i :=
            agree (.inr ⟨⟨i,fit⟩,by dsimp; omega⟩) (mem_univ _)
          rw [show (reader N d).val = _ from reader_add N x y, Nat.testBit_xor, eq, Bool.xor_self]
        · rw [← Nat.mod_eq_of_lt (reader N d).isLt, Nat.testBit_mod_two_pow]
          simp [fit]
      rw [pow_one] at low
      exact low ▸ Nat.mod_lt (reader N d).val (by decide : 0 < 2)
    · intro i hi
      by_cases e : i = j
      · subst i; simpa [d] using xor_of_ne diff
      have eq : x i = y i := agree (.inl ⟨i,mem_erase.mpr ⟨e,hi⟩⟩) (mem_univ _)
      simp [d, e, eq]
  obtain ⟨T,_,s,_,rep⟩ := extend_bits A aff univ (fun x => x j) (fun _ _ _ => rfl) det
  let f : K → Mask (labels N) := Sum.elim (fun _ => unit _) (fun i => single i.val.val i.val.isLt)
  let h := productMask T f
  have eval (z : Group N → Bool) (hz : ∀ i ∈ J, z i = false) :
      h.val (reader N z).val = s * sgn (z j) := by
    rw [← rep]
    refine prod_congr rfl fun k _ => ?_
    cases k with
    | inl i => simp [f, A, hz _ i.property, unit, sgn]
    | inr i => cases e : (reader N z).val.testBit i.val.val <;> simp [f, A, single, e, sgn]
  have sign : s = -1 := by
    let zero : Group N → Bool := fun _ => false
    have z0 : (reader N zero).val = 0 := by simpa [zero] using reader_add N zero zero
    have eq := eval zero (fun _ _ => rfl)
    rw [z0, Mask.zero] at eq
    simp [zero, sgn] at eq
    linarith
  have col (i : Group N) (hi : i ∉ J) : h.val (column N i) = -sgn (decide (j = i)) := by
    unfold column
    rw [eval _ (fun k hk => by simp [show k ≠ i from fun e => hi (e ▸ hk)]), sign, neg_one_mul]
  refine ⟨h, ?_, by simp [col j (by simp [J]), sgn], ?_⟩
  · refine prod_eq_one fun k _ => ?_
    cases k with
    | inl i => rfl
    | inr i =>
      have bit : (1 : ℕ).testBit i.val.val = false := by
        rw [← pow_zero (2 : ℕ), Nat.testBit_two_pow]
        simp [ne_of_lt i.property]
      simp [f, single, bit]
  · intro i hi
    by_contra off
    obtain ⟨ne,out⟩ := not_or.mp (mt mem_insert.mpr off)
    have eq := (mem_filter.mp hi).2
    norm_num [col i (by simp [J,out]), Ne.symm ne, sgn] at eq

/-- A support of size below twice the distance cannot contain the disjoint
    supports of two nontrivial characters. Each active bit can thus be flipped
    alone on the support while preserving every high syndrome bit. -/
theorem free_flip (large : 16 ≤ depth N) (g : Mask (labels N)) (neg : g.val 1 = -1)
    (small : (active N g).card < 2 * dist N) (j : Group N) (hj : j ∈ active N g) :
    ∃ z : Group N → Bool, (reader N z).val < 2 ∧ ∀ i ∈ active N g, z i = decide (i = j) := by
  by_contra blocked
  obtain ⟨h,one,hit,sub⟩ := forced_column (active N g) j blocked
  rw [insert_eq_of_mem hj] at sub
  have rest : active N (joinMask g h) ⊆ active N g \ active N h := by
    intro i hi
    have eq := (mem_filter.mp hi).2
    change g.val (column N i) * h.val (column N i) = -1 at eq
    by_cases on : i ∈ active N h
    · norm_num [(mem_filter.mp (sub on)).2, (mem_filter.mp on).2] at eq
    · have pos := h.sign (column N i) (fun e => on (mem_filter.mpr ⟨mem_univ _,e⟩))
      rw [pos, mul_one] at eq
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,eq⟩,on⟩
  have left : dist N ≤ (active N h).card := active_distance large h ⟨column N j, by norm_num [hit]⟩
  have right : dist N ≤ (active N g \ active N h).card :=
    (active_distance large (joinMask g h) ⟨1, by norm_num [joinMask, neg, one]⟩).trans
      (card_le_card rest)
  rw [card_sdiff_of_subset sub] at right
  have := card_le_card sub
  omega

#check free_flip
#print axioms free_flip
end
end PartialComposition.Secret.Linear.ParityPrice
