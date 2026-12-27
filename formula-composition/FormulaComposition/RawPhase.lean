module

public import FormulaComposition.RootPhase
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace FormulaComposition.Periodic

open Finset Real

variable {k u : ℕ} {z a : ℂ} {κ : ℝ}

private def block (T : Finset (Coord k u)) (j : Fin k) (x : Bits u) : ℝ :=
  ∏ i ∈ T, if i.1 = j then boolSign (x i.2) else 1

private theorem block_phase (hz : ‖z‖ = 1) (hs : z.re ≤ 1 - 2 * κ) (hκ : 0 ≤ κ)
    (hκ' : κ ≤ 1) (T : Finset (Coord k u)) (j : Fin k) (r : Bits u → Bool) :
    ‖cmean (fun x => (block T j x : ℂ) * letter z (r x))‖ ≤
      exp ((if j ∈ T.image Prod.fst then (1 : ℝ) else 0) + κ / 4 * log (clipped r)) := by
  by_cases h : j ∈ T.image Prod.fst
  · rw [ite_eq_left h]
    refine (cmean_norm _ fun x => ?_).trans (one_le_exp ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, letter_unit hz, mul_one,
        block, abs_prod]
      exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => by split <;> simp)
    · have hl : log ((1 : ℝ) / 2) ≤ log (clipped r) :=
        log_le_log (by norm_num) (le_max_left _ _)
      rw [one_div, log_inv] at hl
      have hv : -1 ≤ log (clipped r) := by
        linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith
  rw [ite_eq_right h, zero_add]
  have hb (x : Bits u) : block T j x = 1 := prod_eq_one fun i hi =>
    ite_eq_right (fun e => h (mem_image.mpr ⟨i, hi, e⟩))
  simp_rw [hb, Complex.ofReal_one, one_mul]
  exact separating_phase _ r hκ (fun x y => by
    simpa [letter, boolSign] using letter_pair hz hs (r x) false (r y) false)

/-- A deterministic estimate on one common event, regardless of the number
of monomials or the input width. Each touched block costs at most e. -/
theorem raw_phase (hz : ‖z‖ = 1) (hs : z.re ≤ 1 - 2 * κ) (hκ : 0 ≤ κ) (hκ' : κ ≤ 1)
    (ha : ‖a‖ ≤ 1) (R : Tables k (Bits u)) (hR : envelope R ≤ exp (-(k : ℝ) / 32))
    (T : Finset (Coord k u)) (hT : (T.card : ℝ) ≤ κ * k / 1024) :
    |overlap (fun x => ∏ i ∈ T, boolSign (flatten x i)) (fun x => (a * wave z R x).re)| ≤
      exp (-(κ * k) / 512) := by
  let f (j : Fin k) (x : Bits u) := (block T j x : ℂ) * letter z (R j x)
  have he (x : Fin k → Bits u) : (∏ i ∈ T, boolSign (flatten x i)) * (a * wave z R x).re =
      (a * ∏ j, f j (x j)).re := by
    have hc : (∏ j, block T j (x j)) = ∏ i ∈ T, boolSign (flatten x i) := by
      unfold block
      rw [prod_comm]; simp [flatten]
    unfold f wave
    rw [prod_mul_distrib, ← Complex.ofReal_prod, hc, mul_left_comm, Complex.re_ofReal_mul]
  unfold overlap
  simp_rw [he]
  rw [← cmean_re, cmean_mul, cmean_pi f]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_prod]
  refine (mul_le_of_le_one_left (by positivity) ha).trans ?_
  refine (prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun j _ => block_phase hz hs hκ hκ' T j (R j))).trans ?_
  rw [← exp_sum, sum_add_distrib, sum_boole, ← mul_sum, exp_le_exp]
  have hc : (↑(univ.filter fun i => i ∈ T.image Prod.fst).card : ℝ) ≤ T.card := by
    exact Nat.cast_le.mpr ((card_le_card (fun i hi => (mem_filter.mp hi).2)).trans card_image_le)
  linarith [mul_le_mul_of_nonneg_left (envelope_log _ hR) hκ,
    mul_nonneg hκ (Nat.cast_nonneg k)]

end FormulaComposition.Periodic
