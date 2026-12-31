module

public import AtomCapacity
import all UnorderedGap

@[expose] public section
noncomputable section
namespace Multi.UnorderedGap.Atoms
open Schedule

lemma expense_fit {b : ℕ} (enough : 2^256 ≤ b) : 2 * expense b + 2*b + 5 ≤ b^2 := by
  have log : 256 ≤ Nat.clog 2 b := le_clog_of_pow_le enough
  have scale : 256 * Nat.clog 2 b ≤ b := by
    refine (Nat.mul_le_mul_right _ log).trans ?_
    rw [← sq]
    exact (Nat.pow_le_pow_right (by omega : 0 < Nat.clog 2 b) (by decide : 2 ≤ 24)).trans
      (clog_pow_24_le enough)
  have lower : 32 ≤ b := (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 5 ≤ 256)).trans enough
  have square := Nat.mul_le_mul_right b scale
  have lb := Nat.mul_le_mul_right b lower
  unfold expense
  nlinarith only [square,lb,lower,scale]

lemma dim_cost {s : ℕ} (large : 32 ≤ window s) : dim s + 2 ≤ 2^(expense (window s)+3) := by
  let e := expense (window s)
  let l := Nat.clog 2 (count s)
  have h : l ≤ e := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (count_bound large)
  have fit : dim s ≤ l+Nat.clog 2 (l+2)+2 := (least _).2 (room _)
  have d := clog_le_self (l+2)
  have t : e < 2^e := Nat.lt_two_pow_self
  change dim s + 2 ≤ 2^(e+3)
  rw [pow_add]
  omega

private lemma align (n a r w b e : ℕ) (size : a ≤ 2*n*r*w) (rows : r ≤ 2^e)
    (bits : w ≤ 2^(e+3)) (room : 2*e+2*b+5 ≤ b^2) : 2^(2*b)*a ≤ n*2^(b^2) := by
  calc
    _ ≤ 2^(2*b)*(2*n*2^e*2^(e+3)) := Nat.mul_le_mul_left _
      (size.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ rows) bits))
    _ = n * 2^(2*e+2*b+4) := by
      rw [show 2*e+2*b+4 = 2*b+1+e+(e+3) by omega,pow_add _ (2*b+1+e),pow_add _ (2*b+1),
        pow_add _ (2*b) 1,pow_one]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

/-- One full factor 2^B remains after paying for the logarithmic scale.
    This estimate uses the least middle width and p(s), not p(n₀). -/
theorem dictionary_saving {s : ℕ} (enough : 2^256 ≤ window s) :
    2^(2*window s) * (dictionary s).card ≤ s := by
  have large : 32 ≤ window s :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 5 ≤ 256)).trans enough
  have cost := align _ _ _ _ _ _ (dictionary_size s).2 (count_bound large) (dim_cost large) (expense_fit enough)
  refine cost.trans ?_
  rw [quota_zero]
  exact Nat.div_mul_le_self ..

end Multi.UnorderedGap.Atoms
