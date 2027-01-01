module

public import CountPressure

@[expose] public section
namespace GaussianOrthoplex.Count

/-- The tilted upper-moment endpoint agrees with the sum of all flat row lower bounds.
If each saturated row has weight one half, this is possible only at count `2*d`. -/
theorem flat_count_trace {d m : ℕ} [NeZero d] {θ R : Fin m → ℝ} {D : ℝ}
    (hθ : ∀ i, 0 < θ i) (hS : (∑ i, θ i) = d)
    (hupper : (∑ i, θ i * R i) ≤ d * (1 - z d m) * D / 3)
    (hlower : ∀ i, 2 * D / 3 - D / (6 * θ i) ≤ R i)
    (heq : ∀ i, R i = 2 * D / 3 - D / (6 * θ i) → 2 * θ i = 1) : m = 2 * d := by
  let g (i : Fin m) := θ i * (R i - (2 * D / 3 - D / (6 * θ i)))
  have hg (i : Fin m) : 0 ≤ g i := mul_nonneg (hθ i).le (sub_nonneg.mpr (hlower i))
  have he (i : Fin m) : g i = θ i * R i - θ i * (2 * D / 3) + D / 6 := by
    unfold g
    have hp := hθ i
    field_simp
    ring
  have hs : (∑ i, g i) = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg fun i _ => hg i)
    simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hS,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [count_factor d m]
    linarith only [hupper]
  have hhalf (i : Fin m) : 2 * θ i = 1 := by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hg i)).mp hs i (Finset.mem_univ i)
    exact heq i (sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left (hθ i).ne'))
  have hcast : (m : ℝ) = 2 * d := by
    rw [← hS, Finset.mul_sum]
    simp only [hhalf, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact_mod_cast hcast

end GaussianOrthoplex.Count
