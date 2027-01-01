module

public import PromiseGuardMarkov

@[expose] public section
noncomputable section
namespace PartialComposition.PromiseGuard
open Unbounded.PromiseCode
open Finset
open scoped Classical

open Polynomial
variable {G : Type} [Fintype G] {d : ℕ}

def Series.line (P : Series G) (a b : G → ℝ) : ℝ[X] :=
  ∑ α ∈ P.support, C (P.coeff α) * ∏ i, (C (a i) + C (b i) * X)^α i

lemma Series.line_degree (P : Series G) (a b : G → ℝ)
    (upper : ∀ α ∈ P.support, (∑ i, α i) ≤ 10*d) : (P.line a b).natDegree ≤ 10*d := by
  apply natDegree_sum_le_of_forall_le
  intro α h
  apply (natDegree_C_mul_le _ _).trans
  apply (natDegree_prod_le ..).trans
  apply le_trans _ (upper α h)
  apply sum_le_sum
  intro i _
  apply natDegree_pow_le.trans
  apply mul_le_of_le_one_right (Nat.zero_le _)
  exact (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))

lemma Series.line_eval (P : Series G) (a b : G → ℝ) (t : ℝ) :
    (P.line a b).eval t = P.value (fun i => a i + b i*t) := by
  simp only [line,value,mon,eval_finsetSum,eval_mul,eval_C,eval_prod,eval_pow,eval_add,eval_X]

/-- Move in all coordinates simultaneously. There is no loss in G. -/
theorem Series.plateau (P : Series G) (big : 200 ≤ d)
    (upper : ∀ α ∈ P.support, (∑ i, α i) ≤ 10*d)
    (unit : ∀ y, (∀ i, |y i| ≤ 1) → |P.value y| ≤ 4/3)
    (a : G → ℝ) (center : ∀ i, |a i| ≤ 1/2) (peak : 49/50 ≤ P.value a)
    (y : G → ℝ) (near : ∀ i, |y i-a i| ≤ 1/(d:ℝ)^4) : 19/20 ≤ P.value y := by
  let b := fun i => (d:ℝ)^4/2*(y i-a i)
  have pos : (0:ℝ) < d := Nat.cast_pos.mpr (by omega)
  have cap (i : G) : |b i| ≤ 1/2 := by
    unfold b
    rw [abs_mul,abs_of_pos (by positivity : 0 < (d:ℝ)^4/2)]
    exact (mul_le_mul_of_nonneg_left (near i) (by positivity)).trans_eq (by field_simp)
  have onLine (t : ℝ) (ht : t ∈ Set.Icc (-1:ℝ) 1) : |(P.line a b).eval t| ≤ 4/3 := by
    rw [line_eval]
    apply unit
    intro i
    apply (abs_add_le ..).trans
    rw [abs_mul]
    have e := mul_le_of_le_one_right (abs_nonneg (b i)) (abs_le.mpr ht)
    linarith only [e,center i,cap i]
  have h := drop _ (P.line_degree a b upper) onLine big (by simpa [line_eval] using peak)
  have e : (fun i => a i + b i*(2/(d:ℝ)^4)) = y := by
    funext i
    unfold b
    field_simp
    ring
  rwa [line_eval,e] at h

omit [Fintype G] in
lemma mass_extra (P : Series G) (price : P.mass ≤ 4*Real.exp d) :
    P.mass ≤ Real.exp (↑(d+2:ℕ) : ℝ) := by
  rw [Nat.cast_add,Real.exp_add,mul_comm]
  apply price.trans
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have e := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 2
  rw [← Real.exp_nat_mul,mul_one] at e
  exact (by norm_num : (4:ℝ) ≤ 2^2).trans e

end PartialComposition.PromiseGuard
