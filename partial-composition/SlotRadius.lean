module
public import SlotModel
public import LinearCapacity

@[expose] public section
namespace PartialComposition.Secret.Linear.Slot
open Finset Unbounded

/-- Bernoulli's inequality for the opposite increment bounds a whole block. -/
private theorem block_bound {n : ℕ} {d : ℝ} (pos : 0 < d) (hd : d ≤ 1)
    (scale : (n : ℝ) * d = 1/2) :
    (1 + d)^n ≤ 2 := by
  have lower : 1/2 ≤ (1 + -d)^n := by
    apply le_trans _ (one_add_mul_le_pow (show -2 ≤ -d by linarith) n)
    rw [mul_neg, scale]
    norm_num
  have upper : (1 + d)^n * (1 + -d)^n ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith [sq_nonneg d])
  linarith [mul_le_mul_of_nonneg_left lower (show 0 ≤ (1+d)^n by positivity)]

theorem radius {N t : ℕ} : ∃ a r : ℝ, 0 < a ∧ a ≤ 1/2 ∧
    2 ≤ (↑(2^(2*min t (bits N)+23) : ℕ) : ℝ)*a ∧ 1 < r ∧
    2*a ≤ (1-a)*((r-1)^2/(2*r)) ∧
    1024*(groups N : ℝ)^2 * r^groups N <
      (↑(2^(2*bits N+12+groups N/(384*2^t)) : ℕ) : ℝ) := by
  let x : ℕ := 2^min t (bits N)
  let a : ℝ := 1/(2^22*(x : ℝ)^2)
  let d : ℝ := 1/(768*(x : ℝ))
  have hx : 0 < x := Nat.pow_pos (by decide)
  have hx' : 1 ≤ (x : ℝ) := by exact_mod_cast hx
  have ha : 0 < a := by unfold a; positivity
  have small : a ≤ 1/4 := by
    unfold a
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith
  have hd : 0 < d := by unfold d; positivity
  have step : d ≤ 1/3 := by
    unfold d
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  refine ⟨a, 1+d, ha, by linarith, ?_, by linarith, ?_, ?_⟩
  · rw [Nat.mul_comm 2 (min t (bits N)), pow_add, pow_mul]
    change 2 ≤ (↑(x^2 * 2^23 : ℕ) : ℝ) * a
    push_cast
    unfold a
    field_simp
    norm_num
  · rw [add_sub_cancel_left, ← mul_div_assoc (1-a), le_div_iff₀ (by positivity)]
    have rel : d^2 = 64/9*a := by unfold d a; field_simp; ring
    rw [rel]
    nlinarith [mul_le_mul_of_nonneg_right small ha.le, mul_le_mul_of_nonneg_right step ha.le]
  · let q := groups N / (384*2^t)
    have count : groups N < 384*x*(q+1) := by
      rcases le_total t (bits N) with h | h
      · unfold x q
        rw [min_eq_left h]
        exact Nat.lt_mul_div_succ _ (by positivity)
      · have eq : groups N = x := by simp [groups, x, min_eq_right h]
        rw [eq]
        exact lt_of_lt_of_le (by omega : x < 384*x) (Nat.le_mul_of_pos_right _ (Nat.succ_pos q))
    have block : (1+d)^(384*x) ≤ 2 := by
      apply block_bound hd (by linarith)
      push_cast
      unfold d
      field_simp
      ring
    have growth : (1+d)^groups N ≤ 2^(q+1) := by
      refine (pow_le_pow_right₀ (by linarith : 1 ≤ 1+d) count.le).trans ?_
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) block _
    have kg : 0 < groups N := Nat.pow_pos (by decide)
    calc
      _ ≤ 1024*(groups N : ℝ)^2 * 2^(q+1) := mul_le_mul_of_nonneg_left growth (by positivity)
      _ = 2048*((groups N : ℝ)^2 * 2^q) := by rw [pow_succ]; ring
      _ < 4096*((groups N : ℝ)^2 * 2^q) := mul_lt_mul_of_pos_right (by norm_num) (by positivity)
      _ = _ := by
        rw [Nat.mul_comm 2 (bits N), pow_add, pow_add, pow_mul]
        change _ = (↑(groups N^2 * 2^12 * 2^q : ℕ) : ℝ)
        push_cast
        ring

#check radius
#print axioms radius
end PartialComposition.Secret.Linear.Slot
