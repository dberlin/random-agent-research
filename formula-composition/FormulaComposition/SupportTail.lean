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

variable {X Ω : Type} [Fintype X] [Nonempty X] [Fintype Ω] [Nonempty Ω] {k D : ℕ}

/-- Sampling is coordinatewise; the random blocks are independent, but the
entries inside one block need not be. -/
def draw (sample : Ω → X → Bool) (w : Fin k → Ω) : Tables k X := fun i => sample (w i)

theorem cov_abs (r s : X → Bool) : |cov r s| ≤ 1 := by
  have h := expUnif_cauchy_schwarz (centered r) (centered s)
  simp only [sq] at h
  change cov r s * cov r s ≤ cov r r * cov s s at h
  have hp : 0 ≤ cov s s := expUnif_nonneg fun _ => mul_self_nonneg _
  have h1 (t : X → Bool) : cov t t ≤ 1 := by rw [cov_square]; exact sub_le_self _ (sq_nonneg _)
  have hs := h.trans ((mul_le_of_le_one_left hp (h1 r)).trans (h1 s))
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private theorem truncation (S : Finset (Fin k)) (x : Fin k → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hx' : ∀ i, x i ≤ 1) {a A n : ℝ}
    (ha : 0 < a) (hb : 8 * a = exp (-A - 1)) (hn : 0 ≤ n) :
    (∏ i ∈ S, x i) ^ 2 ≤ exp (-A * S.card) +
      exp (-(8 * a ^ 2 * n) * S.card) * ∏ i ∈ S, exp (a * n * x i) := by
  have hle := prod_le_one₀ (s := S) (fun i _ => hx i) (fun i _ => hx' i)
  have hh := mul_le_of_le_one_right (prod_nonneg (s := S) (fun i _ => hx i)) hle
  rw [sq]
  refine hh.trans ?_
  by_cases h : ∑ i ∈ S, x i ≤ S.card * (8 * a)
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    have hp : 0 < 8 * a := by positivity
    have hpoint (i : Fin k) : x i ≤ exp (-A - 1 + x i / (8 * a)) := by
      rw [exp_add, ← hb, ← div_le_iff₀' hp]
      linarith [add_one_le_exp (x i / (8 * a))]
    refine (prod_le_prod₀ (fun i _ => hx i) (fun i _ => hpoint i)).trans ?_
    rw [← exp_sum, exp_le_exp, sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_div]
    linarith [(div_le_iff₀ hp).mpr h]
  · refine hle.trans ((le_trans ?_ (le_add_of_nonneg_left (exp_pos _).le)))
    rw [← exp_sum, ← exp_add, one_le_exp_iff, ← mul_sum]
    linarith [mul_le_mul_of_nonneg_left (le_of_not_ge h) (show 0 ≤ a * n by positivity)]

omit [Nonempty X] in
private theorem support_mgf {sample : Ω → X → Bool} {a : ℝ} (h : RowBound sample a)
    (R : Tables k X) (S : Finset (Fin k)) :
    expUnif (fun w : Fin k → Ω => ∏ i ∈ S,
      exp (a * Fintype.card X * |cov (R i) (sample (w i))|)) ≤
      exp ((4 * a ^ 2 * Fintype.card X) * S.card) := by
  let f (i : Fin k) (v : Ω) := if i ∈ S then
    exp (a * Fintype.card X * |cov (R i) (sample v)|) else 1
  have he (w : Fin k → Ω) : (∏ i ∈ S, exp (a * Fintype.card X * |cov (R i) (sample (w i))|)) =
      ∏ i, f i (w i) := by simp [f]
  simp_rw [he]
  rw [expUnif_pi f]
  have hp (i : Fin k) : 0 ≤ expUnif (f i) := expUnif_nonneg fun _ => by unfold f; split <;> positivity
  refine (prod_le_prod₀ (g := fun i => if i ∈ S then exp (4 * a ^ 2 * Fintype.card X) else 1)
    (fun i _ => hp i) (fun i _ => ?_)).trans ?_
  · by_cases hi : i ∈ S
    · simpa [f, hi] using h (R i)
    · simp [f, hi, expUnif_const]
  · simp [← exp_nat_mul, mul_comm]

/-- Average a single support over an arbitrary list. Only the exceptional
term pays for replacing the list by the whole space. -/
theorem support_sum {sample : Ω → X → Bool} {a A : ℝ}
    (hr : RowBound sample a) (ha : 0 < a) (hb : 8 * a = exp (-A - 1)) (hA : 0 ≤ A)
    (R : Tables k X) (L : Finset (Fin k → Ω)) (S : Finset (Fin k)) (hd : D ≤ S.card) :
    ∑ w ∈ L, (∏ i ∈ S, cov (R i) (sample (w i))) ^ 2 ≤
      L.card * exp (-A * D) + Fintype.card (Fin k → Ω) * exp (-(4 * a ^ 2 * Fintype.card X) * D) := by
  let n := (Fintype.card X : ℝ)
  let z (w : Fin k → Ω) := ∏ i ∈ S, exp (a * n * |cov (R i) (sample (w i))|)
  have hz (w : Fin k → Ω) : 0 ≤ z w := prod_nonneg fun _ _ => (exp_pos _).le
  have ht (w : Fin k → Ω) : (∏ i ∈ S, cov (R i) (sample (w i))) ^ 2 ≤ exp (-A * S.card) +
      exp (-(8 * a ^ 2 * n) * S.card) * z w := by
    rw [← sq_abs, abs_prod]
    exact truncation _ _ (fun _ => abs_nonneg _) (fun _ => cov_abs _ _) ha hb (Nat.cast_nonneg _)
  refine (sum_le_sum (s := L) (fun w _ => ht w)).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  have hd' := Nat.cast_le (α := ℝ) |>.mpr hd
  refine add_le_add (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left hd' (neg_nonpos.mpr hA))) (Nat.cast_nonneg _)) ?_
  have he : ∑ w ∈ L, z w ≤ exp ((4 * a ^ 2 * n) * S.card) * Fintype.card (Fin k → Ω) := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ L) (fun w _ _ => hz w)).trans ?_
    exact (div_le_iff₀ (by positivity : 0 < (Fintype.card (Fin k → Ω) : ℝ))).mp (support_mgf hr R S)
  refine (mul_le_mul_of_nonneg_left he (exp_pos _).le).trans ?_
  rw [← mul_assoc, ← exp_add, mul_comm _ (Fintype.card (Fin k → Ω) : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply exp_le_exp.mpr
  change _ ≤ -(4 * a ^ 2 * n) * D
  have h0 : 0 ≤ 4 * a ^ 2 * n := by unfold n; positivity
  linarith [mul_le_mul_of_nonneg_left hd' h0]

end FormulaComposition.Smooth
