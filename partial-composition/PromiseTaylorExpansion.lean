module

public import PromiseTaylorRows

@[expose] public section
noncomputable section
namespace PartialComposition.Unbounded.PromiseTaylor
open Finset Secret
open scoped Classical

variable {I Ω : Type} [Fintype I] [Fintype Ω]

/-- Expanding an affine product, each differentiated row contributes one
power of the scalar and the exact zero-mass row, not its absolute value. -/
theorem expand (φ v : I → Ω → ℝ) (p : (I → Ω) → ℝ) (w : ℝ) :
    ∑ S ∈ (univ : Finset I).powerset, mean (chooseRows φ v S) p * w^S.card =
      mean (fun i y => φ i y + w*v i y) p := by
  let u := fun i y => w*v i y
  have scale (S : Finset I) : mean (chooseRows φ v S) p * w^S.card =
      mean (chooseRows φ u S) p := by
    unfold mean
    rw [sum_mul]
    apply sum_congr rfl
    intro x _
    have prod : ∏ i, chooseRows φ u S i (x i) =
        (∏ i, chooseRows φ v S i (x i)) * w^S.card := by
      have e : w^S.card = ∏ i : I, if i ∈ S then w else 1 := by
        rw [prod_ite,filter_mem_eq_inter,univ_inter,prod_const,prod_const_one,mul_one]
      rw [e,← prod_mul_distrib]
      apply prod_congr rfl
      intro i _
      by_cases h : i ∈ S <;> simp [chooseRows,h,u,mul_comm]
    rw [prod,mul_assoc]
  simp_rw [scale]
  have x := expansion φ u p
  rw [sum_erase_eq_sub (by simp),show chooseRows φ u ∅ = φ by ext; simp [chooseRows]] at x
  change _ = mean (fun i y => φ i y + u i y) p
  linarith only [x]

theorem legal_error {v δ : ℝ} (a : I → Ω → ℝ) (p : (I → Ω) → ℝ)
    (nn : ∀ i y, 0 ≤ a i y) (total : ∀ i, ∑ y, a i y = 1)
    (close : ∀ x, (∀ i, a i (x i) ≠ 0) → |p x - v| ≤ δ) : |mean a p - v| ≤ δ := by
  have mass : ∑ x : I → Ω, ∏ i, a i (x i) = 1 := by
    rw [← Fintype.prod_sum a]
    exact prod_eq_one fun i _ => total i
  have id (c : ℝ) : (∑ x : I → Ω, c * ∏ i, a i (x i)) = c := by rw [← mul_sum,mass,mul_one]
  unfold mean
  rw [← id v,← sum_sub_distrib,← id δ]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro x _
  by_cases h : ∏ i, a i (x i) = 0
  · simp [h]
  have pos := prod_nonneg (s:=univ) fun i _ => nn i (x i)
  rw [← sub_mul,abs_mul,abs_of_nonneg pos]
  exact mul_le_mul_of_nonneg_right (close x fun i => prod_ne_zero_iff.mp h i (mem_univ _)) pos

/-- A term containing more corrections than the entire degree vanishes:
at least one corrected factor was constant before integration. -/
theorem vanishes {B : Type} [Fintype B] (φ v : I → Cube B → ℝ)
    (zero : ∀ i, ∑ y, v i y = 0) (S : Finset I) {L : ℕ} (large : L < S.card)
    {p : (I → Cube B) → ℝ} (deg : Deg (blocks fun _ : I => B).coord L p) :
    mean (chooseRows φ v S) p = 0 := by
  refine factor _ (joint_deg deg) (fun F => mean (chooseRows φ v S) F = 0) ?_ ?_
  · intro u t a b
    rw [mean_add,a,b,add_zero]
  intro c n f hn hf
  have witness : ∃ i ∈ S, n i = 0 := by
    by_contra! h
    have a : S.card ≤ ∑ i ∈ S, n i := by
      calc
        _ = S.card * 1 := (mul_one _).symm
        _ ≤ _ := by
          rw [← smul_eq_mul]
          exact card_nsmul_le_sum S n 1 (fun i hi => Nat.one_le_iff_ne_zero.mpr (h i hi))
    exact large.not_ge (a.trans ((sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans hn))
  obtain ⟨i,hi,ni⟩ := witness
  have z := hf i
  rw [ni] at z
  obtain ⟨a,ha⟩ := Deg.zero_const z
  rw [disjoint_mean]
  have kill : ∑ y, chooseRows φ v S i y * f i y = 0 := by
    simp only [chooseRows,ite_eq_left hi,ha,← sum_mul,zero,zero_mul]
  rw [prod_eq_zero (mem_univ i) kill,mul_zero]

end PartialComposition.Unbounded.PromiseTaylor
