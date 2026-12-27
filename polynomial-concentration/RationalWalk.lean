module

public import SpectralThinning
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section
noncomputable section
namespace RationalWalk
open Finset
open scoped BigOperators symmDiff
variable {I : Type*} [DecidableEq I]

theorem flip (S : Finset I) : Function.Involutive (fun R => R ∆ S) := by
  intro R
  ext i
  simp only [mem_symmDiff]
  tauto

private def walk (S R : Finset I) : ℝ := ∑ i ∈ S, if i ∈ R then (-1 : ℝ) else 1

private theorem change (S R : Finset I) : walk S R = ((R ∆ S).card : ℝ) - R.card := by
  have hu : Disjoint (R \ S) (S \ R) := by simp [Finset.disjoint_left]; tauto
  have h := card_sdiff_add_card_inter R S
  rw [show R ∆ S = (R \ S) ∪ (S \ R) by rfl, card_union_of_disjoint hu,
    Nat.cast_add, ← h, Nat.cast_add, inter_comm R S]
  unfold walk
  rw [← sum_filter_add_sum_filter_not S (· ∈ R)]
  have he : (∑ i ∈ S with i ∈ R, if i ∈ R then (-1 : ℝ) else 1) =
      ∑ _i ∈ S ∩ R, (-1 : ℝ) := by
    apply sum_congr (by ext; simp)
    exact fun _ hi => ite_eq_left (mem_inter.mp hi).2
  have he' : (∑ i ∈ S with i ∉ R, if i ∈ R then (-1 : ℝ) else 1) =
      ∑ _i ∈ S \ R, (1 : ℝ) := by
    apply sum_congr (by ext; simp)
    exact fun _ hi => ite_eq_right (mem_sdiff.mp hi).2
  rw [he, he', sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]; ring

variable [Fintype I]
private theorem step {i : I} {S : Finset I} (h : i ∉ S) (f : ℝ → ℝ) :
    2 * (𝔼 R, f (walk (insert i S) R)) = 𝔼 R, (f (walk S R + 1) + f (walk S R - 1)) := by
  rw [two_mul]
  conv_lhs => lhs; rw [← Fintype.expect_equiv (flip {i}).toPerm
    (fun R => f (walk (insert i S) (R ∆ {i}))) _ (by intro; rfl)]
  rw [← expect_add_distrib]
  apply expect_congr rfl
  intro R _
  have he : walk S (R ∆ {i}) = walk S R := by
    apply sum_congr rfl
    intro j hj
    have : j ≠ i := by rintro rfl; contradiction
    simp [mem_symmDiff, this]
  have hi (T : Finset I) : walk (insert i S) T = walk S T + (if i ∈ T then -1 else 1) := by
    rw [walk, sum_insert h, add_comm]; rfl
  rw [hi, hi, he]
  by_cases hr : i ∈ R <;> simp [mem_symmDiff, hr, sub_eq_add_neg, add_comm]

private theorem moments (S : Finset I) :
    (𝔼 R, walk S R) = 0 ∧ (𝔼 R, walk S R ^ 2) = S.card ∧
      (𝔼 R, walk S R ^ 4) ≤ 3 * (S.card : ℝ) ^ 2 := by
  induction S using Finset.induction_on with
  | empty => simp [walk]
  | insert i S hi ih =>
    obtain ⟨h1, h2, h4⟩ := ih
    have u := step hi (fun x => x)
    have v := step hi (fun x => x ^ 2)
    have w := step hi (fun x => x ^ 4)
    have e1 (x : ℝ) : x + 1 + (x - 1) = 2 * x := by ring
    have e2 (x : ℝ) : (x + 1)^2 + (x - 1)^2 = 2 * x^2 + 2 := by ring
    have e4 (x : ℝ) : (x + 1)^4 + (x - 1)^4 = 2 * x^4 + 12 * x^2 + 2 := by ring
    simp only [e1, e2, e4, expect_add_distrib, ← mul_expect, expect_const univ_nonempty, h1, h2]
      at u v w
    rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    exact ⟨by linarith, by linarith, by linarith⟩

/-- The average number of level cuts crossed in the upward direction. -/
theorem multiplier (S : Finset I) : Real.sqrt S.card ≤ 2 * Real.sqrt 3 *
    (𝔼 R : Finset I, (((R ∆ S).card - R.card : ℕ) : ℝ)) := by
  obtain ⟨h1, h2, h4⟩ := moments S
  have pos (R : Finset I) : (((R ∆ S).card - R.card : ℕ) : ℝ) =
      (|walk S R| + walk S R) / 2 := by
    rw [change]
    rcases le_total R.card (R ∆ S).card with h | h
    · rw [Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]; ring
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero,
        abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]; ring
  simp only [pos, ← expect_div, expect_add_distrib, h1, add_zero]
  rcases (Nat.cast_nonneg (α := ℝ) S.card).eq_or_lt with h | h
  · rw [← h, Real.sqrt_zero]
    exact mul_nonneg (by positivity) (div_nonneg (expect_nonneg fun _ _ => abs_nonneg _) (by norm_num))
  let y := Real.sqrt 3 * Real.sqrt S.card
  have hy : y ^ 2 = 3 * (S.card : ℝ) := by
    unfold y
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt h.le]
  have p (x : ℝ) : 3 * (3 * S.card : ℝ) * x^2 ≤ x^4 + 2 * (3 * S.card : ℝ) * y * |x| := by
    rw [← hy]
    have h0 := mul_nonneg (sq_nonneg (|x| - y))
      (show 0 ≤ |x| ^ 2 + 2 * y * |x| by unfold y; positivity)
    have e : |x| ^ 4 = x ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, pow_mul]
    linarith only [h0, e, congrArg (fun z => y ^ 2 * z) (sq_abs x)]
  have he := expect_le_expect (s := univ) fun R _ => p (walk S R)
  simp only [expect_add_distrib, ← mul_expect, h2] at he
  have hh : (S.card : ℝ) ≤ y * 𝔼 R, |walk S R| := by
    apply le_of_mul_le_mul_left _ h
    linarith only [he, h4]
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr h)
  unfold y at hh
  linarith only [hh, Real.sq_sqrt h.le]

end RationalWalk
