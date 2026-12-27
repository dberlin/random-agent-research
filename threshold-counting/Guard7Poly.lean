module

public import Basic

@[expose] public section

/-!
# Signs of rational polynomials at small positive parameters

The perturbation parameter never appears in the algorithm. Every quantity whose
sign the construction needs is a polynomial in the parameter with explicit
rational coefficients, and its sign for all sufficiently small positive
parameters is the sign of its first nonzero coefficient. This file proves that
reading rule and supplies the coefficient shift used to state it.
-/

namespace ThresholdCounting.Guard7
open Polynomial Filter Topology

/-- Drop the lowest `n` coefficients. -/
noncomputable def shift (n : ℕ) (P : ℚ[X]) : ℚ[X] := divX^[n] P

theorem coeff_shift (n : ℕ) (P : ℚ[X]) (k : ℕ) : (shift n P).coeff k = P.coeff (k + n) := by
  induction n generalizing P with
  | zero => simp [shift]
  | succ n ih =>
    rw [shift, Function.iterate_succ_apply]
    rw [show divX^[n] (divX P) = shift n (divX P) from rfl, ih, coeff_divX]
    congr 1

/-- A polynomial with no low coefficients is a power of `X` times the shift. -/
theorem eq_X_pow_mul_shift {n : ℕ} {P : ℚ[X]} (h : ∀ k < n, P.coeff k = 0) :
    P = X ^ n * shift n P := by
  ext k
  by_cases hk : n ≤ k
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [add_comm n m, coeff_X_pow_mul, coeff_shift]
  · rw [h k (not_le.mp hk)]
    symm
    rw [mul_comm, coeff_mul_X_pow']
    simp [hk]

/-- The sign of the first nonzero coefficient. -/
def polySign (P : ℚ[X]) : Bool := decide (0 < P.trailingCoeff)

/-- Evaluate a rational polynomial at a real parameter. -/
noncomputable def evalR (t : ℝ) (P : ℚ[X]) : ℝ := Polynomial.aeval t P

@[simp] theorem evalR_C (t : ℝ) (q : ℚ) : evalR t (C q) = (q : ℝ) := by
  simp [evalR]

@[simp] theorem evalR_add (t : ℝ) (P Q : ℚ[X]) : evalR t (P + Q) = evalR t P + evalR t Q := by
  simp [evalR]

@[simp] theorem evalR_mul (t : ℝ) (P Q : ℚ[X]) : evalR t (P * Q) = evalR t P * evalR t Q := by
  simp [evalR]

@[simp] theorem evalR_sub (t : ℝ) (P Q : ℚ[X]) : evalR t (P - Q) = evalR t P - evalR t Q := by
  simp [evalR]

@[simp] theorem evalR_zero (t : ℝ) : evalR t 0 = 0 := by simp [evalR]

@[simp] theorem evalR_X_pow (t : ℝ) (n : ℕ) : evalR t (X ^ n) = t ^ n := by
  simp [evalR]

theorem evalR_at_zero (P : ℚ[X]) : evalR 0 P = ((P.coeff 0 : ℚ) : ℝ) := by
  conv_lhs => rw [← X_mul_divX_add P]
  simp only [evalR, map_add, map_mul, aeval_X, aeval_C, zero_mul, zero_add,
    eq_ratCast]

theorem evalR_sum {α : Type*} (t : ℝ) (s : Finset α) (f : α → ℚ[X]) :
    evalR t (∑ a ∈ s, f a) = ∑ a ∈ s, evalR t (f a) := by
  simp only [evalR, map_sum]

private theorem continuous_evalR (P : ℚ[X]) : Continuous fun t : ℝ => evalR t P := by
  have h : (fun t : ℝ => evalR t P) = fun t : ℝ => (P.map (algebraMap ℚ ℝ)).eval t := by
    funext t
    simp only [evalR, aeval_def, eval₂_eq_eval_map]
  rw [h]
  exact Polynomial.continuous _

/-- The reading rule: for all sufficiently small positive parameters the value
has the sign of the first nonzero coefficient. A nonzero polynomial is decided
without any numerical infinitesimal. -/
theorem eventually_polySign {P : ℚ[X]} (hP : P ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, decide (0 < evalR t P) = polySign P := by
  set n := P.natTrailingDegree with hn
  set Q := shift n P with hQ
  have hlow : ∀ k < n, P.coeff k = 0 := fun k hk => by
    by_contra hne
    exact absurd (natTrailingDegree_le_of_ne_zero hne) (by omega)
  have hfac : P = X ^ n * Q := eq_X_pow_mul_shift hlow
  have hc : Q.coeff 0 = P.trailingCoeff := by
    rw [hQ, coeff_shift, zero_add, trailingCoeff, hn]
  have hcne : Q.coeff 0 ≠ 0 := by
    rw [hc]
    exact trailingCoeff_ne_zero.mpr hP
  have lim : Tendsto (fun t : ℝ => evalR t Q) (𝓝[>] 0) (𝓝 ((Q.coeff 0 : ℚ) : ℝ)) := by
    have h := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ))
      ((continuous_evalR Q).tendsto 0)
    rwa [evalR_at_zero Q] at h
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  rcases lt_or_gt_of_ne hcne with hneg | hpos'
  · have hsign : ¬ (0 < P.trailingCoeff) := by rw [← hc]; exact hneg.not_gt
    have hlt : ((Q.coeff 0 : ℚ) : ℝ) < 0 := by exact_mod_cast hneg
    filter_upwards [hpos, lim.eventually (eventually_lt_nhds hlt)] with t ht hQt
    have : evalR t P < 0 := by
      rw [hfac, evalR_mul, evalR_X_pow]
      exact mul_neg_of_pos_of_neg (pow_pos ht n) hQt
    simp [polySign, hsign, this.not_gt]
  · have hsign : 0 < P.trailingCoeff := by rw [← hc]; exact hpos'
    have hgt : (0 : ℝ) < ((Q.coeff 0 : ℚ) : ℝ) := by exact_mod_cast hpos'
    filter_upwards [hpos, lim.eventually (eventually_gt_nhds hgt)] with t ht hQt
    have : 0 < evalR t P := by
      rw [hfac, evalR_mul, evalR_X_pow]
      exact mul_pos (pow_pos ht n) hQt
    simp [polySign, hsign, this]

end ThresholdCounting.Guard7
