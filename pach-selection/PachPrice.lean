module

public import Mathlib
public import PachBasis

@[expose] public section

namespace PachSelection

open Matrix Finset

/-- Charge the affine factor to the two lower bounds on a single eigenvalue.
This form needs no division, even when `a` vanishes. -/
private lemma affine_price_le {a γ ξ b : ℝ} (hγ : 0 < γ) (ha : 0 ≤ a)
    (hab : a ≤ b) (hξb : γ * ξ ≤ b) :
    a * (1 + γ ^ 2 * ξ) ≤ Real.exp (γ * a) * b := by
  calc
    _ = a + (γ * a) * (γ * ξ) := by ring
    _ ≤ b + (γ * a) * b := add_le_add hab (mul_le_mul_of_nonneg_left hξb (mul_nonneg hγ.le ha))
    _ = (γ * a + 1) * b := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (ha.trans hab)

/-- Clipped capacity before the Gram determinant estimate. Spectra and weights
are sorted independently, in increasing order. The first `n` directions pay
only the linear factor; `a` is unrestricted there. This includes both `n = 0`
and `n = d`, and requires no common eigenbasis. -/
theorem clipped_spectral_det_lower_bound {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {B : Fin d → Matrix (Fin d) (Fin d) ℝ} {z a : Fin d → ℝ}
    (hA : A.PosSemidef) (hB : ∀ i, (B i).PosSemidef)
    (hsum : (1 - ∑ i, B i).PosSemidef) (htr : ∀ i, (B i).trace ≤ 1)
    {ε : ℝ} (hmass : (d : ℝ) - ε ≤ ∑ i, (B i).trace) (hε : ε < 1)
    (hz : ∀ i, 0 < z i) (n : ℕ) {γ : ℝ} (hγ : 0 < γ)
    (ha : ∀ i, n ≤ i.val → 0 ≤ a i) (hcost : (∑ i : Fin d with n ≤ i.val, a i) ≤ 3 * d)
    (haA : let α := hA.isHermitian.eigenvalues
           ∀ i : Fin d, n ≤ i.val → a i ≤ α (Tuple.sort α i))
    (hBA : let α := hA.isHermitian.eigenvalues
           let ξ := (weighted_isHermitian hB z).eigenvalues
           ∀ i, γ * ξ (Tuple.sort ξ i) ≤ α (Tuple.sort α i)) :
    let f (i : Fin d) (x : ℝ) := if i.val < n then γ * x else 1 + γ ^ 2 * x
    Real.exp (-3 * γ * d) * (∏ i : Fin d with n ≤ i.val, a i) *
      (∏ i, f i ((1 - ε) * z (Tuple.sort z i))) ≤ A.det := by
  let α := hA.isHermitian.eigenvalues
  let ξ := (weighted_isHermitian hB z).eigenvalues
  have hBz : (∑ i, z i • B i).PosSemidef :=
    posSemidef_sum _ fun i _ => (hB i).smul (hz i).le
  have hξ (i) : 0 ≤ ξ (Tuple.sort ξ i) := hBz.eigenvalues_nonneg _
  have hdet : A.det = ∏ i, α (Tuple.sort α i) := by
    rw [Equiv.prod_comp (Tuple.sort α) α, hA.isHermitian.det_eq_prod_eigenvalues]
    rfl
  intro f
  rw [mul_assoc, show -3 * γ * (d : ℝ) = -(γ * (3 * d)) by ring, Real.exp_neg,
    inv_mul_le_iff₀ (Real.exp_pos _), hdet]
  refine (mul_le_mul_of_nonneg_left (spectral_mixed_prod_le hB hsum htr hmass hε hz n hγ)
    (prod_nonneg fun i hi => ha i (mem_filter.mp hi).2)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (Real.exp_monotone (mul_le_mul_of_nonneg_left hcost hγ.le))
    (prod_nonneg fun i _ => hA.eigenvalues_nonneg (Tuple.sort α i)))
  rw [Finset.mul_sum, Real.exp_sum, prod_filter, prod_filter,
    ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
  · have hx := hξ i
    by_cases hi : i.val < n
    · simpa only [ite_eq_left hi, ite_eq_right (not_le.mpr hi), one_mul] using mul_nonneg hγ.le hx
    · have hi' := le_of_not_gt hi
      simp only [ite_eq_left hi', ite_eq_right hi]
      exact mul_nonneg (ha i hi') (add_nonneg zero_le_one (mul_nonneg (sq_nonneg _) hx))
  · by_cases hi : i.val < n
    · simpa only [ite_eq_left hi, ite_eq_right (not_le.mpr hi), one_mul] using hBA i
    · have hi' := le_of_not_gt hi
      simp only [ite_eq_left hi', ite_eq_right hi]
      exact affine_price_le hγ (ha i hi') (haA i hi') (hBA i)

end PachSelection
