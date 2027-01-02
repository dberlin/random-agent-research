module

public import ExteriorConeChebLift

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Seed
open Finset

/-- Symmetric Laurent coefficients, with the constant mode counted once. -/
def f (N : ℕ) (c : ℕ → ℝ) (z : ℝ) :=
  c 0 + 2 * ∑ i ∈ range N, c (i+1) * Hermite.mode (i+1) z

private def basis (j : ℕ) (z : ℝ) := if j = 0 then 1 else 2 * Hermite.mode j z

private lemma f_sum (N : ℕ) (c : ℕ → ℝ) (z : ℝ) :
    f N c z = ∑ j ∈ range (N+1), c j * basis j z := by
  rw [sum_range_succ', f, mul_sum, add_comm (c 0)]
  simp only [basis, Nat.succ_ne_zero, ite_false, ite_true, mul_one]
  congr 1
  exact sum_congr rfl fun i _ => by ring

private lemma companion_sum (N k : ℕ) (hk : k ≤ N) (z : ℝ) :
    companion k ((z+2.25)/5.5) =
      ∑ j ∈ range (N+1), if j < k ∧ (k-j)%2 = 1 then basis j z else 0 := by
  induction k using Nat.twoStepInduction with
  | zero => simp [companion]
  | one =>
    rw [sum_range_succ']
    simp [companion, basis]
  | more k ih _ =>
    simp only [companion_step]
    rw [ih (by omega),
      show 2 * cheb01 (k+1) ((z+2.25)/5.5) =
        ∑ j ∈ range (N+1), if k+1 = j then basis j z else 0 by
          simp [show k+1 < N+1 by omega, basis, Hermite.mode], ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> first | omega | simp

lemma hasDerivAt_mode (k : ℕ) (z : ℝ) :
    HasDerivAt (Hermite.mode k) (4 * k * companion k ((z+2.25)/5.5) / 11) z := by
  have h := ((hasDerivAt_id' z).add_const 2.25).div_const 5.5
  exact ((mode_deriv k _).comp z h).congr_deriv (by ring)

private lemma basis_deriv (k : ℕ) (z : ℝ) :
    HasDerivAt (basis k) (8 * k * companion k ((z+2.25)/5.5) / 11) z := by
  unfold basis
  by_cases hk : k = 0
  · subst k
    simpa using hasDerivAt_const z (1:ℝ)
  simp only [hk, ite_false]
  exact ((hasDerivAt_mode k z).const_mul 2).congr_deriv (by ring)

/-- The coefficient transform returns eleven times the physical derivative.
The coefficients may depend arbitrarily on a fixed reciprocal coordinate. -/
theorem hasDerivAt_f {N : ℕ} {c d : ℕ → ℝ}
    (h : ∀ j ≤ N, d j = 8 * ∑ k ∈ range (N+1),
      if j < k ∧ (k-j)%2 = 1 then (k:ℝ) * c k else 0) (z : ℝ) :
    HasDerivAt (f N c) (f N d z / 11) z := by
  rw [show f N c = _ from funext (f_sum N c), f_sum N d]
  refine (HasDerivAt.fun_sum (u := range (N+1))
    (fun k _ => (basis_deriv k z).const_mul (c k))).congr_deriv ?_
  have hd : ∑ j ∈ range (N+1), d j * basis j z =
      ∑ j ∈ range (N+1), ∑ k ∈ range (N+1),
        8 * (if j < k ∧ (k-j)%2 = 1 then (k:ℝ) * c k else 0) * basis j z := by
    refine sum_congr rfl fun j hj => ?_
    rw [h j (by simpa using hj), mul_sum, sum_mul]
  rw [hd, sum_comm, sum_div]
  refine sum_congr rfl fun k hk => ?_
  rw [companion_sum N k (by simpa using hk), mul_sum, sum_div, mul_sum, sum_div]
  refine sum_congr rfl fun j _ => ?_
  split <;> ring

end SphericalCovering.AngularLoss.Exterior.C16.Cone.Seed
