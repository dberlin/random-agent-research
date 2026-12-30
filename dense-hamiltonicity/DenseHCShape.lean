module

public import DenseHCParameters
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace DenseHC.Parameters

private theorem exp_gt (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega

theorem choose_digits (b : ℕ) (hb : 2 ≤ b) : ∃ k : ℕ, 2 ≤ k ∧ 2^k ≤ 2*b ∧ b ≤ 2^k := by
  have ex : ∃ k : ℕ, 2 ≤ k ∧ b ≤ 2^k := ⟨b,hb,(exp_gt b).le⟩
  let k := Nat.find ex
  obtain ⟨hk,hb'⟩ := Nat.find_spec ex
  refine ⟨k,hk,?_,hb'⟩
  change 2 ≤ k at hk
  by_cases h : k = 2
  · rw [h]; omega
  have prev := Nat.find_min ex (show k-1 < Nat.find ex by change k-1 < k; omega)
  have hu : 2^(k-1) < b := by omega
  calc
    2^k = 2^(k-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
    _ ≤ 2*b := by omega

/-- Take the fewest macro digits that allow all remaining digits to be colors. -/
theorem rectangle (w T : ℕ) (ht : 2 ≤ T) :
    ∃ m t : ℕ, 1 ≤ m ∧ 1 ≤ t ∧ t ≤ T ∧ m*m*t = 2^w ∧ (m = 1 ∨ T < 4*t) := by
  have ex : ∃ d : ℕ, 2^(w-2*d) ≤ T := by
    refine ⟨w,?_⟩
    rw [show w-2*w = 0 by omega,pow_zero]
    omega
  let d := Nat.find ex
  have fit : 2^(w-2*d) ≤ T := Nat.find_spec ex
  have maxd : d ≤ w/2 := by
    apply Nat.find_min' ex
    have lo : w-2*(w/2) ≤ 1 := by omega
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) lo).trans (by simpa using ht)
  refine ⟨2^d,2^(w-2*d),Nat.pow_pos (by decide),Nat.pow_pos (by decide),fit,?_,?_⟩
  · rw [← pow_add,← pow_add,show d+d+(w-2*d) = w by omega]
  · by_cases h : d = 0
    · left; rw [h,pow_zero]
    right
    have prev := Nat.find_min ex (show d-1 < Nat.find ex by change d-1 < d; omega)
    rw [show w-2*(d-1) = 2+(w-2*d) by omega,pow_add] at prev
    exact Nat.lt_of_not_ge prev

/-- A fixed slack for the finitely many alphabets below the asymptotic range. -/
def slack : ℕ := (24^12)^2

theorem overhead {k w : ℕ} (hk : 2 ≤ k) (hw : 2^k ≤ 4*w) :
    (((2*k)^k)^2)^2 ≤ slack^2 * 2^w := by
  by_cases h : 12 ≤ k
  · exact (small_overhead h hw).trans (Nat.le_mul_of_pos_left _ (by unfold slack; positivity))
  have le : (2*k)^k ≤ 24^12 :=
    (Nat.pow_le_pow_left (by omega : 2*k ≤ 24) k).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hs : ((2*k)^k)^2 ≤ slack := Nat.pow_le_pow_left le 2
  exact (Nat.pow_le_pow_left hs 2).trans (Nat.le_mul_of_pos_right _ (by positivity))

def factor : ℕ := 4096^2 * 49 * (slack^2 + 16)

theorem shape (w : ℕ) (hw : 1 ≤ w) :
    ∃ k m t : ℕ, 2*w ≤ 2^k ∧ t ≤ Fintype.card (Pair (2*k))^k ∧ m*m*t = 2^w ∧
      let q := (2*k)^k
      (4096 * (m*q + t*(2*w) + 2*w + m + q + t + 1))^2 ≤ factor * (2^w * (2*w)) := by
  let b := 2*w
  have hb : 2 ≤ b := by unfold b; omega
  obtain ⟨k,hk,lo,hi⟩ := choose_digits b hb
  let q := (2*k)^k
  let T := Fintype.card (Pair (2*k))^k
  have ht : 2 ≤ T := by
    have h := cardPair (2*k)
    have hc : 2 ≤ Fintype.card (Pair (2*k)) := by nlinarith
    have hp : 0 < Fintype.card (Pair (2*k)) := by omega
    exact hc.trans (by simpa only [pow_one] using Nat.pow_le_pow_right hp (by omega : 1 ≤ k))
  obtain ⟨m,t,hm,hp,fit,eq,alt⟩ := rectangle w T ht
  refine ⟨k,m,t,hi,fit,eq,?_⟩
  have hq : 0 < q := Nat.pow_pos (by omega : 0 < 2*k)
  obtain ⟨low,high⟩ := matching_bounds (by omega : 1 ≤ k) lo hi
  change T*b ≤ q^2 at low
  change q^2 ≤ 4*(T*b) at high
  have ov : (q^2)^2 ≤ slack^2 * 2^w := overhead hk (by unfold b at lo; omega)
  let R := (slack^2+16) * (2^w*b)
  have bound : (q^2)^2 ≤ R := by
    apply ov.trans
    unfold R
    exact Nat.mul_le_mul (by omega) (Nat.le_mul_of_pos_right _ (by omega))
  have qq : q^2 ≤ (q^2)^2 := Nat.le_self_pow (by decide) _
  have mq : (m*q)^2 ≤ R := by
    rcases alt with h|h
    · rw [h,one_mul]; exact qq.trans bound
    calc
      (m*q)^2 = m^2*q^2 := mul_pow _ _ _
      _ ≤ m^2*(4*(4*t*b)) := Nat.mul_le_mul_left _ (high.trans
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h.le)))
      _ = 16*(2^w*b) := by rw [← eq]; ring
      _ ≤ R := Nat.mul_le_mul_right _ (by omega)
  have tb : t*b ≤ q^2 := (Nat.mul_le_mul_right _ fit).trans low
  have mm := Nat.le_mul_of_pos_right m (show 0 < q from hq)
  have tt := Nat.le_mul_of_pos_right t (show 0 < b by omega)
  have bb := Nat.le_mul_of_pos_left b (show 0 < t from hp)
  have qm := Nat.le_mul_of_pos_left q (show 0 < m from hm)
  let u := max (m*q) (q^2)
  have hu : u^2 ≤ R := by
    unfold u
    rcases le_total (m*q) (q^2) with h|h
    · rw [max_eq_right h]; exact bound
    · rw [max_eq_left h]; exact mq
  have small : m*q + t*b + b + m + q + t + 1 ≤ 7*u := by unfold u; omega
  change (4096 * (m*q + t*b + b + m + q + t + 1))^2 ≤ factor * (2^w*b)
  calc
    _ ≤ (4096 * (7*u))^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ small) 2
    _ = 4096^2 * 49 * u^2 := by ring
    _ ≤ 4096^2 * 49 * R := Nat.mul_le_mul_left _ hu
    _ = _ := by unfold R factor; ring

end DenseHC.Parameters
