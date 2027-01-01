module

public import PromiseGuardUnique
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section
namespace PartialComposition.PromiseGuard
open Unbounded.PromiseCode
open Finset
open scoped Classical

variable {A : Type} [Fintype A] {d r : ℕ}

/-- A guard power of 32d already pays for the entire squared mass. -/
lemma residual (hd : 0 < d) (hr : 32*d ≤ r) :
    (4/5:ℝ)^r * (2 * (Real.exp d)^2) ≤ 1/10 := by
  have z : (4/5:ℝ)^32 * Real.exp 1 ^ 2 ≤ 1/20 := by
    calc
      _ ≤ (4/5:ℝ)^32 * 3^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _) (by positivity)
      _ ≤ _ := by norm_num
  calc
    _ ≤ (4/5:ℝ)^(32*d) * (2 * (Real.exp d)^2) := mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hr) (by positivity)
    _ = 2 * ((4/5:ℝ)^32 * Real.exp 1 ^ 2)^d := by
      have exp : Real.exp d = Real.exp 1 ^ d := by rw [← Real.exp_nat_mul,mul_one]
      rw [exp,pow_mul,mul_pow,← pow_mul (Real.exp 1) d 2,← pow_mul (Real.exp 1) 2 d,Nat.mul_comm d 2]
      ring
    _ ≤ 2*(1/20:ℝ)^d := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) z _) (by norm_num)
    _ ≤ _ := by
      have b := pow_le_of_le_one (by norm_num : (0:ℝ) ≤ 1/20) (by norm_num) hd.ne'
      linarith only [b]

def term (r : ℕ) (l : A → Bool) (u p : A → ℝ) (a : A) := sgn (l a) * (u a ^ r * p a ^ 2)

def guard (r : ℕ) (l : A → Bool) (u p : A → ℝ) := (∑ a, term r l u p a) / 2

lemma small_sum (l : A → Bool) (u p : A → ℝ) (hd : 0 < d) (hr : 32*d ≤ r)
    (mass : ∑ a, p a ^ 2 ≤ 2*(Real.exp d)^2) (S : Finset A)
    (tail : ∀ a ∈ S, |u a| ≤ 4/5) : |∑ a ∈ S, term r l u p a| ≤ 1/10 := by
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ a ∈ S, (4/5:ℝ)^r * p a ^ 2 := by
      apply sum_le_sum
      intro a ha
      rw [term,abs_mul,abs_sgn,one_mul,abs_mul,abs_pow,abs_of_nonneg (sq_nonneg (p a))]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (tail a ha) _) (sq_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      have b : ∑ a ∈ S, p a ^ 2 ≤ 2*(Real.exp d)^2 :=
        (sum_le_univ_sum_of_nonneg (fun a => sq_nonneg (p a))).trans mass
      exact (mul_le_mul_of_nonneg_left b (by positivity)).trans (residual hd hr)

theorem bounded (l : A → Bool) (u p : A → ℝ) (hd : 0 < d) (hr : 32*d ≤ r)
    (mass : ∑ a, p a ^ 2 ≤ 2*(Real.exp d)^2) (unit : ∀ a, |u a| ≤ 1)
    (sep : ∀ a b, 4/5 < |u a| → 4/5 < |u b| → a=b) (cap : ∀ a, |p a| ≤ 4/3) :
    |guard r l u p| ≤ 1 := by
  rw [guard,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  by_cases any : ∃ a, 4/5 < |u a|
  · obtain ⟨a,ha⟩ := any
    have b := small_sum l u p hd hr mass (univ.erase a) fun j hj =>
      le_of_not_gt fun h => (mem_erase.mp hj).1 (sep j a h ha)
    have main : |term r l u p a| ≤ (4/3:ℝ)^2 := by
      rw [term,abs_mul,abs_sgn,one_mul,abs_mul,abs_pow,abs_pow]
      exact (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (abs_nonneg _) (unit a))).trans
        (pow_le_pow_left₀ (abs_nonneg _) (cap a) _)
    rw [← sum_erase_add _ _ (mem_univ a),div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    exact (abs_add_le ..).trans ((add_le_add b main).trans (by norm_num))
  push Not at any
  linarith only [small_sum l u p hd hr mass univ (fun a _ => any a)]

theorem hit (l : A → Bool) (u p : A → ℝ) (hd : 0 < d) (hr : 32*d ≤ r)
    (mass : ∑ a, p a ^ 2 ≤ 2*(Real.exp d)^2)
    (sep : ∀ a b, 4/5 < |u a| → 4/5 < |u b| → a=b) (a : A) (h : u a = 1)
    (peak : 19/20 ≤ p a) : 1/3 ≤ sgn (l a)*guard r l u p := by
  have ha : 4/5 < |u a| := by rw [h,abs_one]; norm_num
  have b := small_sum l u p hd hr mass (univ.erase a) fun j hj =>
    le_of_not_gt fun z => (mem_erase.mp hj).1 (sep j a z ha)
  have s : |sgn (l a) * ∑ j ∈ univ.erase a, term r l u p j| ≤ 1/10 := by
    rw [abs_mul,abs_sgn,one_mul]; exact b
  rw [guard,← sum_erase_add _ _ (mem_univ a),← mul_div_assoc,mul_add,
    show term r l u p a = sgn (l a) * (u a ^ r * p a ^ 2) from rfl,
    h,one_pow,one_mul,← mul_assoc,← sq,sgn_sq,one_mul]
  have q := pow_le_pow_left₀ (by norm_num) peak 2
  linarith only [q,(abs_le.mp s).1]

end PartialComposition.PromiseGuard
