module

public import SpliceModel
public import Mathlib.Tactic.Ring

@[expose] public section
namespace AdaptiveMCSP

/-- The power bound following Lemma 6, with `m` edges and `m + 1` roles. -/
theorem splice_power_bound {z t w m D : ℕ} (hD : 1 ≤ D) (hm : 1 ≤ m) (hw : 1 ≤ w)
    (hzt : z ≤ t)
    (splice : ∀ l : ℕ, 1 ≤ l → z * l ^ m ≤
      D * (t * (m + 1) ^ (m + 1) + m * w * l * l ^ m)) :
    z ^ (m + 1) ≤ (4 * D * (m + 1) * w) ^ m * (2 * D * (t * (m + 1) ^ (m + 1))) := by
  let b := 2 * D * m * w
  have hb : 0 < b := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hD) hm) hw
  have scale : 2 * b ≤ 4 * D * (m + 1) * w := by
    calc
      2 * b = 4 * D * m * w := by unfold b; ring
      _ ≤ _ := Nat.mul_le_mul_right w (Nat.mul_le_mul_left _ (Nat.le_succ m))
  rw [pow_succ z]
  by_cases small : z < b
  · exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) m)
      (hzt.trans ((Nat.le_mul_of_pos_right t (Nat.pow_pos (Nat.succ_pos m))).trans
        (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) hD))))
  let l := z / b
  have hl : 1 ≤ l := Nat.div_pos (Nat.le_of_not_lt small) hb
  have round : z ≤ 4 * D * (m + 1) * w * l := by
    calc
      z ≤ b * (l + 1) := (Nat.lt_mul_div_succ z hb).le
      _ ≤ b * (l + l) := Nat.mul_le_mul_left b (Nat.add_le_add_left hl l)
      _ = 2 * b * l := by ring
      _ ≤ _ := Nat.mul_le_mul_right l scale
  have cost : 2 * (D * (m * w * l * l ^ m)) ≤ z * l ^ m := by
    calc
      _ = l * b * l ^ m := by unfold b; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.div_mul_le_self z b)
  have bound : l ^ m * z ≤ 2 * D * (t * (m + 1) ^ (m + 1)) := by
    have h := splice l hl
    rw [Nat.mul_add] at h
    rw [Nat.mul_comm (l ^ m), Nat.mul_assoc 2 D]
    omega
  calc
    _ ≤ (4 * D * (m + 1) * w * l) ^ m * z := Nat.mul_le_mul_right z (Nat.pow_le_pow_left round m)
    _ = (4 * D * (m + 1) * w) ^ m * (l ^ m * z) := by rw [Nat.mul_pow, Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ bound

#check splice_power_bound
#print axioms splice_power_bound

end AdaptiveMCSP
