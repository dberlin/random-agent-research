module

public import LawSigned
public import LawMinimum

@[expose] public section
noncomputable section
namespace PartialComposition.ProductLaw.Finite
open scoped Real
variable {I : Type} [Fintype I] {w b : I → ℝ} {d ε : ℝ}

lemma necessary (hw : ∀ i, 0 < w i) (hb : ∀ i, |b i| ≤ 1) (he : ε < 1)
    (hd : 0 ≤ d) (err : approxError .unconstrained w b d ≤ ε) :
    totalS w b - π * totalT w b / Real.sqrt (2*(1-ε)) ≤ d := by
  have h : 0 < 2*(1-ε) := by linarith
  have pos := Real.sqrt_pos.mpr h
  by_contra! bad
  obtain ⟨A,lo,hi⟩ := exists_between
    (show π * totalT w b / Real.sqrt (2*(1-ε)) < totalS w b-d by linarith)
  have nn : 0 ≤ π * totalT w b := mul_nonneg Real.pi_pos.le (Real.sqrt_nonneg _)
  have ha := lt_of_le_of_lt (div_nonneg nn pos.le) lo
  have price := (signed_bound hw hb hd ha (by linarith)).trans err
  have low := pow_lt_pow_left₀ ((div_lt_iff₀ pos).mp lo) nn (show (2:ℕ) ≠ 0 by decide)
  rw [mul_pow,mul_pow,Real.sq_sqrt h.le] at low
  have high := (div_lt_iff₀ (show 0 < 2*A^2 by positivity)).mpr
    (show π^2*totalT w b^2 < (1-ε)*(2*A^2) by linarith only [low])
  linarith only [price,high]

/-- `lawbound`, finite clause. The least attainable cost is taken over
    real densities under the selected convention and full ℓ₁ error.
    No nonempty-family, positive-scale, or strict-bias hypothesis. -/
theorem lawbound (hw : ∀ i, 0 < w i) (hb : ∀ i, |b i| ≤ 1)
    (he : 0 < ε) (he' : ε < 1) (conv : Convention) :
    ∃ d : ℝ, IsLeast (costs conv w b ε) d ∧
      totalS w b - π * totalT w b / Real.sqrt (2*(1-ε)) ≤ d ∧
      d ≤ totalS w b + Real.sqrt (4/ε^2-1) * totalT w b := by
  obtain ⟨D,least,up⟩ := least_cost hw hb he he' conv
  obtain ⟨hD,f,hf,hfit⟩ := least.1
  exact ⟨D,least,necessary hw hb he' hD
    ((approxError_le_of_feasible (feasible_unconstrained_of hf)).trans hfit),up⟩

end PartialComposition.ProductLaw.Finite
