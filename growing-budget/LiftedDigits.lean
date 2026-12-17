module
public import LiftedFrequency

@[expose] public section
noncomputable section
namespace GrowingBudget.FreqModel
open Finset
variable {m : ℕ}

private theorem digit_sum {n k : ℕ} (hk : k < 2^n) :
    (∑ j : Fin n, if k.testBit j.val then 2^j.val else 0) = k := by
  induction n generalizing k with
  | zero => simp at hk; simp [hk]
  | succ n ih =>
    rw [pow_succ] at hk
    rw [Fin.sum_univ_succ]
    have e : (∑ j : Fin n, if k.testBit j.succ.val then 2^j.succ.val else 0) = 2 * (k/2) := by
      conv => rhs; rw [← ih (k := k/2) (by omega), mul_sum]
      simp [Fin.val_succ, Nat.testBit_succ, pow_succ', mul_ite]
    rw [e]
    rcases Nat.mod_two_eq_zero_or_one k with h|h <;> simp [Nat.testBit_zero, h] <;> omega

theorem value_bits_sum (x : Input m) : value x = 2^m + ∑ j, if x j then 2^j.val else 0 := by
  obtain ⟨k,rfl⟩ := (digits m).surjective x
  rw [value, Equiv.symm_apply_apply]
  exact congrArg (2^m + ·) (digit_sum k.isLt).symm

def bitSum (E : Finset (Fin m)) (u : Bits E) : ℕ := ∑ j : ↥E, if u j then 2^j.val.val else 0

private def pad {E : Finset (Fin m)} (u : Bits E) : Input m :=
  fun i => if h : i ∈ E then u ⟨i,h⟩ else false

private theorem pad_sum {E : Finset (Fin m)} (u : Bits E) :
    bitSum E u = ∑ j, if pad u j then 2^j.val else 0 := by
  rw [← sum_subset (subset_univ E) (fun j _ hj => by simp [pad, hj]),
    ← sum_attach E]
  simp [pad, bitSum]

private theorem pad_val {E : Finset (Fin m)} (u : Bits E) :
    bitSum E u = ((digits m).symm (pad u)).val := by
  have h := value_bits_sum (pad u)
  rw [value, ← pad_sum] at h
  exact (Nat.add_left_cancel h).symm

theorem bitSum_inj (E : Finset (Fin m)) : Function.Injective (bitSum E) := by
  intro x y h
  rw [pad_val, pad_val] at h
  have e := (digits m).symm.injective (Fin.ext h)
  funext j
  simpa [pad] using congrFun e j.val

theorem bitSum_lt {E : Finset (Fin m)} (u : Bits E) : bitSum E u < 2^m := by
  rw [pad_val]; exact Fin.isLt _

def outside (E : Finset (Fin m)) (z : Input m) := ∑ j ∈ E, if z j then 2^j.val else 0

theorem value_box {A B : Finset (Fin m)} (hab : Disjoint A B) (z : Input m)
    (u : Bits A) (v : Bits B) :
    value (box A B z u v) = (2^m + outside (A ∪ B)ᶜ z) + bitSum A u + bitSum B v := by
  have e : outside (A ∪ B)ᶜ z =
      ∑ j, if j ∈ (A ∪ B)ᶜ then (if z j then 2^j.val else 0) else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]; rfl
  rw [value_bits_sum, pad_sum, pad_sum, e, add_assoc (2^m), add_assoc (2^m),
    ← sum_add_distrib, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  by_cases ha : j ∈ A
  · simp [pad, box, ha, disjoint_left.mp hab ha]
  · by_cases hb : j ∈ B <;> simp [pad, box, ha, hb]

end GrowingBudget.FreqModel
