module

public import FormulaComposition.RegularTables
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace FormulaComposition.Smooth

open Real

variable {k u D : ℕ} {a B δ : ℝ}

noncomputable def tilt (B : ℝ) := exp (-(2 * B + 6) - 1) / 8
noncomputable def rate (B : ℝ) := tilt B ^ 2 / 64
noncomputable def cutoff (B δ : ℝ) := min (rate B / 2) ((δ / 8) ^ 2 / 4)

theorem tilt_pos (B : ℝ) : 0 < tilt B := by unfold tilt; positivity

theorem rate_pos (B : ℝ) : 0 < rate B := by unfold rate tilt; positivity

theorem cutoff_pos (B : ℝ) (hδ : 0 < δ) : 0 < cutoff B δ := by
  have := rate_pos B
  unfold cutoff; positivity

theorem scale_threshold (B : ℝ) : ∃ u₀ : ℕ, ∀ u ≥ u₀, 1 ≤ u ∧
    2 ≤ tilt B ^ 4 * (2 : ℝ) ^ u ∧ 2 * B + 6 ≤ tilt B ^ 2 * (2 : ℝ) ^ u := by
  have hp := tilt_pos B
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (max (2 / tilt B ^ 4) ((2 * B + 6) / tilt B ^ 2))
    (by norm_num : (1 : ℝ) < 2)
  refine ⟨max 1 n, fun u hu => ⟨(le_max_left _ _).trans hu, ?_, ?_⟩⟩
  · rw [mul_comm, ← div_le_iff₀ (by positivity)]
    exact ((le_max_left _ _).trans hn.le).trans (pow_le_pow_right₀ (by norm_num) ((le_max_right _ _).trans hu))
  · rw [mul_comm (tilt B ^ 2), ← div_le_iff₀ (by positivity)]
    exact ((le_max_right _ _).trans hn.le).trans (pow_le_pow_right₀ (by norm_num) ((le_max_right _ _).trans hu))

theorem unrestricted_failure (hδ : 0 < δ) (hδ' : δ ≤ 1) (hd : δ * k ≤ D) (hd1 : 1 ≤ D)
    (hk : 2 ≤ k) (hku : (k : ℝ) ≤ (2 : ℝ) ^ (cutoff B δ * (2 : ℝ) ^ u))
    (E : Tables k (Bits u) → Prop)
    (h : prob (fun R => Regular D R ∧ E R) ≤ exp (-(tilt B ^ 2 * D) * 2 ^ u / 64)) :
    prob E ≤ exp (-cutoff B δ * 2 ^ u) := by
  let N := (2 : ℝ) ^ u
  let b := cutoff B δ
  have hN : 0 ≤ N := by unfold N; positivity
  have h1 : 1 ≤ b * N := by
    by_contra! hh
    have hh' := rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hh
    rw [rpow_one] at hh'
    exact (not_lt.mpr (show (2 : ℝ) ≤ k by exact_mod_cast hk)) (hku.trans_lt hh')
  have h2 : b * N ≤ (δ / 8) ^ 2 / 4 * N := mul_le_mul_of_nonneg_right (min_le_right _ _) hN
  have h3 : b * N ≤ rate B / 2 * N := mul_le_mul_of_nonneg_right (min_le_left _ _) hN
  have hh := regular_tail (u := u) hδ hδ' hd (by change 1 ≤ (δ / 8) ^ 2 * N; linarith)
    (hku.trans (rpow_le_rpow_of_exponent_le (by norm_num) (by
      change b * N ≤ (δ / 8) ^ 2 / 2 * N; linarith)))
  refine (prob_split (P := fun R => ¬ Regular D R) (Q := fun R => Regular D R ∧ E R)
    (fun R he => or_iff_not_imp_left.mpr fun hr => ⟨not_not.mp hr, he⟩)).trans ((add_le_add hh h).trans ?_)
  have h4 : 2 * b * N ≤ tilt B ^ 2 * D * N / 64 := by
    have hD : (1 : ℝ) ≤ D := by exact_mod_cast hd1
    unfold rate at h3
    linarith [mul_le_mul_of_nonneg_right hD (mul_nonneg (sq_nonneg (tilt B)) hN)]
  calc
    _ ≤ exp (-2 * b * N) + exp (-2 * b * N) := by
      apply add_le_add <;> apply exp_le_exp.mpr
      · change -((δ / 8) ^ 2 / 2) * N ≤ _; linarith
      · change -(tilt B ^ 2 * D) * N / 64 ≤ _; linarith
    _ ≤ exp (b * N) * exp (-2 * b * N) := by
      rw [← two_mul]
      exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (b * N)]) (exp_pos _).le
    _ = exp (-b * N) := by rw [← exp_add]; congr 1; ring

end FormulaComposition.Smooth
