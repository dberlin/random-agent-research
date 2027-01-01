module

public import PromiseCodeBinomial
public import QueryAmplifier

@[expose] public section
noncomputable section
namespace PartialComposition.Unbounded.PromiseCode
open Finset Polynomial Quantum.Amplifier
open scoped Classical

variable {a B m : ℕ}

def base (a B : ℕ) := (C (high a B) - (Chebyshev.T ℝ a).comp
    (1+(1-C (B:ℝ)*X)*C ((B:ℝ)⁻¹))) * C ((high a B+1)⁻¹)

lemma base_eval (t : ℝ) : (base a B).eval t = amp a B (B*t) := by
  simp [base,amp,eval_comp,div_eq_mul_inv]

lemma base_degree (a B : ℕ) : (base a B).natDegree ≤ a := by
  unfold base
  apply (natDegree_mul_C_le _ _).trans
  apply (natDegree_sub_le _ _).trans
  apply max_le (by simp)
  apply natDegree_comp_le.trans
  rw [Chebyshev.natDegree_T,Int.natAbs_natCast]
  apply mul_le_of_le_one_right (Nat.zero_le _)
  apply (natDegree_add_le _ _).trans
  apply max_le (by simp)
  apply (natDegree_mul_C_le _ _).trans
  exact (natDegree_sub_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))

lemma base_interval (p : 0 < B) (fit : 64*B ≤ a^2) {t : ℝ}
    (low : 1/(B:ℝ) ≤ t) (upper : t ≤ 1) :
    31/32 ≤ (base a B).eval t ∧ (base a B).eval t ≤ 1 := by
  have pos : (0:ℝ) < B := by positivity
  have left : 1 ≤ (B:ℝ)*t := by rw [mul_comm]; exact (div_le_iff₀ pos).mp low
  have right : (B:ℝ)*t ≤ B := mul_le_of_le_one_right pos.le upper
  have h : 65 ≤ high a B := by
    have step : 64 ≤ (a:ℝ)^2 * (1/(B:ℝ)) := by
      rw [← mul_div_assoc,mul_one,le_div_iff₀ pos]
      exact_mod_cast fit
    exact (show (65:ℝ) ≤ 1+(a:ℝ)^2*(1/(B:ℝ)) by linarith).trans
      (Quantum.Amplifier.growth a (by positivity))
  have mid : |1+(1-B*t)/(B:ℝ)| ≤ 1 := by
    have lo : -1 ≤ (1-B*t)/(B:ℝ) := (le_div_iff₀ pos).mpr (by linarith)
    have hi : (1-B*t)/(B:ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) pos.le
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨l,u⟩ := abs_le.mp (Chebyshev.abs_eval_T_real_le_one (a:ℤ) mid)
  have den : 0 < high a B+1 := by linarith
  rw [base_eval,amp,le_div_iff₀ den,div_le_iff₀ den]
  constructor <;> linarith

def cutoff (m : ℕ) (P : ℝ[X]) := ∑ j ∈ (Finset.range (2*m+1)).filter (fun j => m ≤ j),
  P^j * (1-P)^(2*m-j) * C ((2*m).choose j:ℝ)

theorem factor_gate (hm : 0 < m) (p : 0 < B) (fit : 64*B ≤ a^2) :
    ∃ R : ℝ[X], R.natDegree ≤ 2*m*a ∧
      ∀ t : ℝ, 1/(B:ℝ) ≤ t → t ≤ 1 → |t^m * R.eval t - 1| ≤ 1/8 := by
  let P := base a B
  have div : X ∣ P := by rw [X_dvd_iff,coeff_zero_eq_eval_zero]; simp [P,base_eval,at_zero]
  have dvd : X^m ∣ cutoff m P := by
    apply Finset.dvd_sum
    intro j hj
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    exact (pow_dvd_pow X (mem_filter.mp hj).2).trans (pow_dvd_pow_of_dvd div j)
  have deg : (cutoff m P).natDegree ≤ 2*m*a := by
    apply natDegree_sum_le_of_forall_le
    intro j hj
    have le : j ≤ 2*m := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hj).1)
    apply (natDegree_mul_C_le _ _).trans
    have sub : (1-P).natDegree ≤ a := (natDegree_sub_le _ _).trans (max_le (by simp) (base_degree a B))
    have h := natDegree_mul_le_of_le (natDegree_pow_le_of_le j (base_degree a B))
      (natDegree_pow_le_of_le (2*m-j) sub)
    rwa [← Nat.add_mul,Nat.add_sub_of_le le] at h
  obtain ⟨R,eq⟩ := dvd
  refine ⟨R,?_,fun t low hi => ?_⟩
  · by_cases z : R = 0
    · simp [z]
    rw [eq,natDegree_X_pow_mul _ z] at deg
    exact (Nat.le_add_right _ _).trans deg
  · have e : half m (P.eval t) = t^m * R.eval t := by
      simpa only [cutoff,half,eval_finsetSum,eval_mul,eval_pow,eval_sub,eval_one,eval_C,eval_X] using
        congrArg (eval t) eq
    rw [← e]
    exact near_one hm (base_interval p fit low hi).1 (base_interval p fit low hi).2

end PartialComposition.Unbounded.PromiseCode
