module

public import ScalarCharge
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace PartialComposition.ScalarLimit
open Finset Polynomial

def phi (J : ℕ) : ℂ[X] :=
  ∏ j ∈ range (J+1), (X^(2^j)*(C 2-X^(2^j)))^(2^(J-j))

def threshold (J : ℕ) := (J+1)*2^J

lemma factorization (J : ℕ) :
    phi J = X^(threshold J) * ∏ j ∈ range (J+1), (C 2-X^(2^j))^(2^(J-j)) := by
  have h : (∑ j ∈ range (J+1), 2^j*2^(J-j)) = threshold J := by
    calc
      _ = ∑ _j ∈ range (J+1), 2^J := sum_congr rfl fun j hj => by
        rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hj))]
      _ = _ := by rw [sum_const,card_range,smul_eq_mul,threshold]
  unfold phi
  simp_rw [mul_pow,← pow_mul,prod_mul_distrib,Finset.prod_pow_eq_pow_sum,h]

lemma zero_order (J : ℕ) : (∀ d < threshold J, (phi J).coeff d = 0) ∧
    (phi J).coeff (threshold J) ≠ 0 := by
  rw [factorization]
  constructor
  · intro d hd
    rw [coeff_X_pow_mul',ite_eq_right hd.not_ge]
  · rw [coeff_X_pow_mul',ite_eq_left le_rfl,tsub_self,coeff_zero_eq_eval_zero,eval_prod]
    refine prod_ne_zero_iff.mpr fun j _ => ?_
    rw [eval_pow,eval_sub,eval_C,eval_pow,eval_X,zero_pow (by positivity : (2:ℕ)^j ≠ 0),sub_zero]
    exact pow_ne_zero _ (by norm_num)

lemma evaluation (J : ℕ) (z : ℂ) :
    (phi J).eval z = ∏ j ∈ range (J+1), (z^(2^j)*(2-z^(2^j)))^(2^(J-j)) := by
  rw [phi,eval_prod]
  simp only [eval_pow,eval_mul,eval_sub,eval_C,eval_X]

lemma at_one (J : ℕ) : (phi J).eval 1 = 1 := by norm_num [evaluation]

lemma unit_interval (J : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ∃ y : ℝ, y ∈ Set.Icc (0:ℝ) 1 ∧ (phi J).eval (x:ℂ) = (y:ℂ) := by
  let f (j : ℕ) := (x^(2^j)*(2-x^(2^j)))^(2^(J-j))
  have b (j : ℕ) : 0 ≤ f j ∧ f j ≤ 1 := by
    have h := pow_nonneg hx.1 ((2:ℕ)^j)
    have l : x^((2:ℕ)^j) ≤ 1 := pow_le_one₀ hx.1 hx.2
    have p := mul_nonneg h (show 0 ≤ 2-x^((2:ℕ)^j) by linarith)
    exact ⟨pow_nonneg p _,pow_le_one₀ p (by nlinarith [sq_nonneg (1-x^((2:ℕ)^j))])⟩
  refine ⟨∏ j ∈ range (J+1), f j,⟨prod_nonneg (fun j _ => (b j).1),
    prod_le_one₀ (fun j _ => (b j).1) (fun j _ => (b j).2)⟩,?_⟩
  rw [evaluation,Complex.ofReal_prod]
  simp only [f,Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_ofNat]

end PartialComposition.ScalarLimit
