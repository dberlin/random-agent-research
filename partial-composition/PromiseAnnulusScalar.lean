module

public import PromiseGuardMass
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section
namespace PartialComposition.PromiseGuard.Annulus
open Finset
open scoped Classical

variable {K M R : ℕ}

def tol (K : ℕ) := (1/2:ℝ)^K

def unitPhase (t : ℝ) := Complex.exp (t * Complex.I)

@[simp] lemma norm_phase (t : ℝ) : ‖unitPhase t‖ = 1 := Complex.norm_exp_ofReal_mul_I t

def term (z : ℂ) (j : ℕ) := z^j / j.factorial

lemma norm_term (z : ℂ) (j : ℕ) : ‖term z j‖ = ‖z‖^j / j.factorial := by
  simp [term]

lemma mass (z : ℂ) (R : ℕ) : ∑ j : Fin R, ‖term z j.val‖ ≤ Real.exp ‖z‖ := by
  simp only [norm_term]
  rw [Fin.sum_univ_eq_sum_range (fun j => ‖z‖^j / j.factorial)]
  exact Real.sum_le_exp_of_nonneg (norm_nonneg _) R

/-- An exponential tilt gives the geometric slack without Stirling. -/
lemma tilt {t : ℝ} (ht : 0 ≤ t) (cut : 8*t + K ≤ (M:ℝ)) :
    Real.exp (2*t) ≤ tol K * 2^M := by
  have e : K ≤ M := by exact_mod_cast (by linarith : (K:ℝ) ≤ M)
  have h : 4*t ≤ ((M-K:ℕ):ℝ) := by rw [Nat.cast_sub e]; linarith
  have sq : (Real.exp (2*t))^2 ≤ ((2:ℝ)^(M-K))^2 := by
    rw [← pow_mul (2:ℝ),Nat.mul_comm (M-K) 2,pow_mul,← Real.exp_nat_mul]
    have a : (↑(2:ℕ):ℝ)*(2*t) ≤ ((M-K:ℕ):ℝ)*1 := by push_cast; linarith
    apply (Real.exp_le_exp.mpr a).trans
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_three.le.trans (by norm_num)) _
  have equal : tol K * 2^M = (2:ℝ)^(M-K) := by
    unfold tol
    rw [div_pow,one_pow,div_mul_eq_mul_div,one_mul,div_eq_iff (by positivity : (2:ℝ)^K ≠ 0)]
    rw [← pow_add,Nat.sub_add_cancel e]
  rw [equal]
  nlinarith [show (0:ℝ) ≤ 2^(M-K) by positivity]

lemma scaled (z : ℂ) (j : ℕ) :
    2^j * ‖term z j‖ = (2*‖z‖)^j / j.factorial := by
  rw [norm_term,← mul_div_assoc,mul_pow]

lemma remainder (z : ℂ) (cut : 8*‖z‖ + K ≤ (M:ℝ)) :
    ‖Complex.exp z - ∑ j ∈ Finset.range M, term z j‖ ≤ 2 * tol K := by
  have a : ‖z‖ / (M.succ:ℝ) ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity),Nat.cast_succ]
    linarith [norm_nonneg z,Nat.cast_nonneg (α:=ℝ) K]
  have b := (Real.pow_div_factorial_le_exp (2*‖z‖) (by positivity) M).trans
    (tilt (norm_nonneg z) cut)
  rw [← scaled,norm_term,mul_comm (tol K)] at b
  apply (Complex.exp_bound' a).trans
  rw [mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < 2^M)).mp b) (by norm_num)

lemma discarded (z : ℂ) (cut : 8*‖z‖ + K ≤ (M:ℝ)) (R : ℕ) :
    ∑ j ∈ (univ : Finset (Fin R)).filter (fun i => M ≤ i.val), ‖term z j.val‖ ≤ tol K := by
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < 2^M)).mp
  rw [mul_sum,mul_comm (2^M) (tol K)]
  calc
    _ ≤ ∑ j ∈ (univ : Finset (Fin R)).filter (fun i => M ≤ i.val),
        (2*‖z‖)^j.val / j.val.factorial := by
      apply sum_le_sum
      intro j hj
      rw [← scaled]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (mem_filter.mp hj).2)
        (norm_nonneg _)
    _ ≤ ∑ j : Fin R, (2*‖z‖)^j.val / j.val.factorial :=
      sum_le_univ_sum_of_nonneg fun _ => by positivity
    _ ≤ _ := by
      rw [Fin.sum_univ_eq_sum_range (fun j => (2*‖z‖)^j / j.factorial)]
      exact (Real.sum_le_exp_of_nonneg (by positivity) R).trans (tilt (norm_nonneg z) cut)

end PartialComposition.PromiseGuard.Annulus
