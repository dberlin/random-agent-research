module

public import FormulaComposition.Covariance
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace FormulaComposition.Smooth

open Finset Real

variable {X : Type} [Fintype X] [Nonempty X] {k D : ℕ} {R : Tables k X}

structure Regular (D : ℕ) (R : Tables k X) : Prop where
  full : Full R
  lower : ∀ z, exp (-(D : ℝ)) ≤ Fintype.card (Bits k) * law R z
  variance : ∀ S : Finset (Fin k), exp (-(D : ℝ)) ≤ ∏ i ∈ S, cov (R i) (R i)

private theorem exp_lower {δ : ℝ} (hδ : 0 ≤ δ) (h1 : δ ≤ 1) : exp (-δ) ≤ 1 - δ / 2 := by
  rw [exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp δ) (by linarith))
  nlinarith

theorem regular_of_bias {δ : ℝ} (hδ : 0 ≤ δ) (h1 : δ ≤ 1) (hd : δ * k ≤ D)
    (hr : ∀ i, |bias (R i)| ≤ δ / 2) : Regular D R := by
  have hm (i : Fin k) (b : Bool) : exp (-δ) ≤ 2 * mass (R i) b := by
    refine (exp_lower hδ h1).trans ?_
    rw [mass_identity]
    cases b <;> norm_num [boolSign] <;> linarith [(abs_le.mp (hr i)).1, (abs_le.mp (hr i)).2]
  have hp (S : Finset (Fin k)) : exp (-(D : ℝ)) ≤ ∏ _ ∈ S, exp (-δ) := by
    have hs : (S.card : ℝ) ≤ k := by exact_mod_cast (show S.card ≤ k by simpa using card_le_univ S)
    rw [prod_const, ← exp_nat_mul, exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left hs hδ]
  refine ⟨fun i b => by linarith [hm i b, exp_pos (-δ)], ?_, ?_⟩
  · intro z
    have hc : (Fintype.card (Bits k) : ℝ) = ∏ _i : Fin k, (2 : ℝ) := by simp [Bits]
    rw [hc, law, ← prod_mul_distrib]
    exact (hp univ).trans (prod_le_prod₀ (fun _ _ => (exp_pos _).le) (fun i _ => hm i _))
  · intro S
    refine (hp S).trans (prod_le_prod₀ (fun _ _ => (exp_pos _).le) (fun i _ => ?_))
    refine (exp_lower hδ h1).trans ?_
    rw [cov_square, ← sq_abs]
    nlinarith [hr i, abs_nonneg (bias (R i))]

theorem Balanced.regular (h : Balanced R) (D : ℕ) : Regular D R :=
  regular_of_bias le_rfl zero_le_one (by simp) fun i => by simp [h i]

omit [Nonempty X] in
theorem Regular.density_energy (h : Regular D R) (ψ : Bits k → ℝ) :
    overlap (density ψ R) (density ψ R) ≤ exp D * expUnif (fun z => ψ z ^ 2) := by
  let f (z : Bits k) := ψ z / (Fintype.card (Bits k) * law R z : ℝ)
  rw [show overlap (density ψ R) (density ψ R) = overlap ψ f from change_measure h.full ψ f,
    ← expUnif_mul]
  apply expUnif_mono
  intro z
  have hl := h.lower z
  have hpos := (exp_pos _).trans_le hl
  change ψ z * (ψ z / _) ≤ _
  rw [← mul_div_assoc, ← sq, div_le_iff₀ hpos, mul_right_comm]
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _), mul_comm _ (exp D)] at hl
  exact le_mul_of_one_le_left (sq_nonneg _) hl

theorem Regular.coeff_energy (h : Regular D R) {ψ : Bits k → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hs : expUnif (fun z => ψ z ^ 2) ≤ (2 : ℝ) ^ (2 * C * D)) :
    ∑ S : Finset (Fin k), coeff ψ R S ^ 2 ≤ exp ((2 * C + 2) * D) := by
  have he := h.density_energy ψ
  rw [density_kernel h.full h.full] at he
  apply le_of_mul_le_mul_right _ (exp_pos (-(D : ℝ)))
  rw [sum_mul]
  refine le_trans (sum_le_sum fun S _ => ?_) (he.trans ?_)
  · rw [← sq]
    exact mul_le_mul_of_nonneg_left (h.variance S) (sq_nonneg _)
  · have hh : (2 : ℝ) ^ (2 * C * D) ≤ exp (2 * C * D) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), exp_le_exp]
      exact mul_le_of_le_one_left (by positivity)
        (by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])
    refine (mul_le_mul_of_nonneg_left (hs.trans hh) (exp_pos _).le).trans ?_
    rw [← exp_add, ← exp_add, exp_le_exp]; linarith

end FormulaComposition.Smooth
