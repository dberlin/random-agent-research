module

public import FormulaComposition.SupportTail
public import FormulaComposition.DualEnergy
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace FormulaComposition.Smooth

open Finset Real

variable {X Ω : Type} [Fintype X] [Nonempty X] [Fintype Ω] [Nonempty Ω] {k D : ℕ}
  {B a : ℝ} {R Q : Tables k X} {f g : (Fin k → X) → ℝ}

/-- Support and energy are measured in the centered, unnormalized basis.
The witness coefficients can vary with the sample. -/
def Spectral (D : ℕ) (B : ℝ) (R : Tables k X) (f : (Fin k → X) → ℝ) : Prop :=
  ∃ c : Finset (Fin k) → ℝ, (∀ S, S.card < D → c S = 0) ∧ (∑ S, c S ^ 2 ≤ exp (B * D)) ∧
    ∀ x, f x = ∑ S, c S * tensor R S x

omit [Nonempty X] in
theorem spectral_zero (R : Tables k X) (D : ℕ) (B : ℝ) : Spectral D B R (fun _ => 0) :=
  ⟨fun _ => 0, fun _ _ => rfl, by simp [le_of_lt (exp_pos _)], by simp⟩

theorem Dual.spectral {C γ : ℝ} {H : Bits k → Bool} {ψ : Bits k → ℝ}
    (h : Dual D C γ H ψ) (hC : 0 ≤ C) (hr : Regular D R) :
    Spectral D (2 * C + 2) R (density ψ R) :=
  ⟨coeff ψ R, coeff_zero h.pure R, hr.coeff_energy hC h.smooth, density_expansion hr.full ψ⟩

private theorem spectral_pair (c : Finset (Fin k) → ℝ)
    (hf : ∀ x, f x = ∑ S, c S * tensor R S x) (hg : Spectral D B Q g) :
    overlap f g ^ 2 ≤ (∑ S, c S ^ 2 * (∏ i ∈ S, cov (R i) (Q i)) ^ 2) * exp (B * D) := by
  obtain ⟨d, _, hd, he⟩ := hg
  have hpair : overlap f g = ∑ S, (c S * ∏ i ∈ S, cov (R i) (Q i)) * d S := by
    rw [funext hf, funext he, overlap_sum_left univ (fun S x => c S * tensor R S x)]
    apply sum_congr rfl
    intro S _
    rw [overlap_scale, overlap_sum_right univ _ (fun T x => d T * tensor Q T x)]
    have ht (T) : overlap (tensor R S) (fun x => d T * tensor Q T x) =
        d T * overlap (tensor R S) (tensor Q T) := by
      unfold overlap
      simp_rw [mul_left_comm _ (d T), expUnif_mul]
    simp [ht, tensor_kernel, mul_ite]; ring
  rw [hpair]
  refine (sum_mul_sq_le_sq_mul_sq univ _ d).trans ?_
  simp only [mul_pow]
  exact mul_le_mul_of_nonneg_left hd (sum_nonneg fun _ _ => by positivity)

/-- Cauchy–Schwarz puts both coefficient factors on the fixed side of
this row. No union bound over supports or restriction on k/D is required. -/
theorem spectral_rows {sample : Ω → X → Bool} (hr : RowBound sample a) (ha : 0 < a)
    (hB : 0 ≤ B) (hb : 8 * a = exp (-(2 * B + 6) - 1))
    (G : (Fin k → Ω) → (Fin k → X) → ℝ) (hg : ∀ w, Spectral D B (draw sample w) (G w))
    (hf : Spectral D B R f) (L : Finset (Fin k → Ω)) :
    ∑ w ∈ L, overlap f (G w) ^ 2 ≤
      exp (B * D) ^ 2 * (L.card * exp (-(2 * B + 6) * D) +
        Fintype.card (Fin k → Ω) * exp (-(4 * a ^ 2 * Fintype.card X) * D)) := by
  obtain ⟨c, hp, hc, he⟩ := hf
  let U := L.card * exp (-(2 * B + 6) * D) +
    Fintype.card (Fin k → Ω) * exp (-(4 * a ^ 2 * Fintype.card X) * D)
  have hpos : 0 ≤ U := by unfold U; positivity
  refine (sum_le_sum (s := L) (fun w _ => spectral_pair c he (hg w))).trans ?_
  rw [← sum_mul, sum_comm]
  have hi (S : Finset (Fin k)) : (∑ w ∈ L, c S ^ 2 *
      (∏ i ∈ S, cov (R i) (draw sample w i)) ^ 2) ≤ c S ^ 2 * U := by
    by_cases hs : S.card < D
    · simp [hp S hs]
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (support_sum hr ha hb (by linarith) R L S
      (le_of_not_gt hs)) (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_right (sum_le_sum (fun S _ => hi S)) (exp_pos _).le).trans ?_
  rw [← sum_mul, mul_right_comm]
  rw [sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (exp_pos _).le) hpos

end FormulaComposition.Smooth
