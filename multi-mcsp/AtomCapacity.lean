module

public import AtomKeep
import all AtomWindow

@[expose] public section
noncomputable section
namespace Multi.UnorderedGap.Atoms
open Finset Lookup Schedule

lemma masks_bound {w : ℕ} (hw : 2 ≤ w) (m : ℕ) : (masks w 0 m).card ≤ 2*w^m := by
  let T := fun j => (univ : Finset (Fin w)).powersetCard j
  have inc : (masks w 0 m).card ≤ ((range (m+1)).biUnion T).card := by
    refine card_le_card_of_injOn (fun i => binaryCode w i.val) ?_ ?_
    · intro i hi
      exact mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hi).2.2),
        mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
    · exact fun x _ y _ e => Fin.ext (binaryCode_inj x.isLt y.isLt e)
  have step (j) : (T j).card ≤ w^j := by
    have factor := Nat.descFactorial_le_pow w j
    rw [Nat.descFactorial_eq_factorial_mul_choose] at factor
    rw [show T j = (univ : Finset (Fin w)).powersetCard j from rfl,card_powersetCard,
      card_univ,Fintype.card_fin]
    exact (Nat.le_mul_of_pos_left _ (Nat.factorial_pos j)).trans factor
  refine (inc.trans card_biUnion_le).trans ((sum_le_sum (fun i _ => step i)).trans ?_)
  clear inc step
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,pow_succ]
    have t := Nat.mul_le_mul_left (w^m) hw
    omega

lemma rows_bound (s m : ℕ) : rows s m ≤ 2 * modulus s m * second s m ^ (m+1) := by
  have t : 2 ≤ second s m := (modulus_spec _ _).2.1.two_le
  exact (Nat.mul_le_mul_left (modulus s m) (Nat.mul_le_mul_left (second s m)
    (masks_bound t m))).trans_eq (by rw [pow_succ]; ring)

lemma second_bound {s : ℕ} (large : 32 ≤ window s) :
    second s (arity s) ≤ 2^(4*Nat.clog 2 (window s)) := by
  let b := window s
  have hb : 32 ≤ b := large
  have width := arity_fit large
  have log := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (first_window large le_rfl width)
  have fit : floorPrime (modulus s (arity s)) (arity s) ≤ 2*b^2*(2*b) := by
    apply max_le
    · have : 0 < b := by omega
      apply Nat.succ_le_of_lt
      positivity
    · exact Nat.mul_le_mul (pair width) log
  have base : b ≤ 2^Nat.clog 2 b := Nat.le_pow_clog (by decide) b
  calc
    _ ≤ 2*(2*b^2*(2*b)) := (modulus_spec _ _).2.2.1.trans (Nat.mul_le_mul_left _ fit)
    _ = 8*b^3 := by ring
    _ ≤ 2^Nat.clog 2 b * (2^Nat.clog 2 b)^3 := Nat.mul_le_mul ((by omega : 8 ≤ b).trans base)
      (Nat.pow_le_pow_left base 3)
    _ = _ := by rw [← pow_mul,← pow_add]; unfold b; congr 1; ring

def expense (b : ℕ) := 1 + 2*b + 4*Nat.clog 2 b * (2*b+1)

lemma count_bound {s : ℕ} (large : 32 ≤ window s) : count s ≤ 2^expense (window s) := by
  have q := first_window large le_rfl (arity_fit large)
  have r := Nat.pow_le_pow_left (second_bound large) (arity s+1)
  have more := Nat.pow_le_pow_right (by positivity : 0 < 2^(4*Nat.clog 2 (window s)))
    (Nat.add_le_add_right (arity_fit large) 1)
  refine (rows_bound s (arity s)).trans ((Nat.mul_le_mul (Nat.mul_le_mul_left 2 q)
    (r.trans more)).trans_eq ?_)
  rw [expense,pow_add _ (1+2*window s),pow_mul _ (4*Nat.clog 2 (window s)),pow_add _ 1,pow_one]

end Multi.UnorderedGap.Atoms
