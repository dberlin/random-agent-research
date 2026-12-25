module
public import SlotGrowth
public import LinearCapacity
public import LinearExpansion

@[expose] public section
namespace PartialComposition.Secret.Linear.Slot
open Finset Unbounded

/-- Apply Bernoulli to the opposite increment, keeping the small excess over one. -/
private theorem fine_bound {n : ℕ} {d u : ℝ} (hd : 0 < d) (step : d ≤ 1)
    (hu : 0 < u) (small : u ≤ 1) (scale : (n : ℝ)*d = u/192) :
    (1+d)^n ≤ 1+u := by
  have lower : 1-u/192 ≤ (1 + -d)^n := by
    apply le_trans _ (one_add_mul_le_pow (show -2 ≤ -d by linarith) n)
    rw [mul_neg, scale, sub_eq_add_neg]
  have upper : (1+d)^n * (1 + -d)^n ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith [sq_nonneg d])
  apply le_of_mul_le_mul_right _ (show 0 < 1-u/192 by linarith)
  refine (mul_le_mul_of_nonneg_left lower (by positivity : 0 ≤ (1+d)^n)).trans (upper.trans ?_)
  nlinarith [mul_le_mul_of_nonneg_right small hu.le]

theorem fine {N : ℕ} (large : 16 ≤ depth N) :
    ∃ M L : ℝ, 0 < M ∧ M < L ∧
      Growth (Group N) (Fin (2^(8*bits N+23))) (groups N) M ∧
      L^(2 * groups N) ≤ 1 + 1/(groups N : ℝ)^2 := by
  let k := groups N
  let x := (k : ℝ)^4
  let a : ℝ := 1/(2^22*x^2)
  let d : ℝ := 1/(768*x)
  have hk : 0 < k := lt_of_lt_of_le (by decide : 0 < 128) (group_bound large).2.1
  have one : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hx : 1 ≤ x := one_le_pow₀ one
  have ha : 0 < a := by unfold a; positivity
  have small : a ≤ 1/4 := by
    unfold a
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith
  have hd : 0 < d := by unfold d; positivity
  have step : d ≤ 1/3 := by
    unfold d
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hr : 1 < 1+d := by linarith
  refine ⟨(1+d)^k, (1+d)^(2*k), by positivity, pow_lt_pow_right₀ hr (by omega), ?_, ?_⟩
  · have room : 2 ≤ (Fintype.card (Fin (2^(8*bits N+23))) : ℝ)*a := by
      rw [Fintype.card_fin, Nat.mul_comm 8 (bits N), pow_add, pow_mul]
      change 2 ≤ (↑(k^8 * 2^23 : ℕ) : ℝ) * a
      push_cast
      unfold a x
      field_simp
      norm_num
    have reach : 2*a ≤ (1-a)*(((1+d)-1)^2/(2*(1+d))) := by
      rw [add_sub_cancel_left, ← mul_div_assoc (1-a), le_div_iff₀ (by positivity)]
      have rel : d^2 = 64/9*a := by unfold d a; field_simp; ring
      rw [rel]
      nlinarith [mul_le_mul_of_nonneg_right small ha.le, mul_le_mul_of_nonneg_right step ha.le]
    let : NeZero (groups N) := ⟨hk.ne'⟩
    simpa only [Group, Fintype.card_fin] using growth (G := Group N) ha (by linarith) room hr reach
  · rw [← pow_mul]
    apply fine_bound hd (by linarith)
    · change 0 < 1/(k : ℝ)^2
      positivity
    · exact one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ one) |>.trans (by norm_num)
    · change (↑(2*k*(2*k) : ℕ) : ℝ)*d = 1/(k : ℝ)^2/192
      push_cast
      unfold d x
      field_simp
      ring

#check fine
#print axioms fine
end PartialComposition.Secret.Linear.Slot
