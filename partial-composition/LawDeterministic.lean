module

public import LawReduced

@[expose] public section
noncomputable section
namespace PartialComposition.ProductLaw.Finite
open scoped Real
variable {I : Type} [Fintype I] {w b : I → ℝ} {ε : ℝ}

/-- The finite refinement immediately before (lawtilt). Exact factors
    are retained in the center, but only varying signs enter the width. -/
theorem reduced_interval (hw : ∀ i, 0 < w i) (hb : ∀ i, |b i| ≤ 1)
    (he : 0 < ε) (he' : ε < 1) (conv : Convention) :
    ∃ d : ℝ, IsLeast (costs conv w b ε) d ∧
      totalS w b - π*reducedT w b / Real.sqrt (2*(1-ε)) ≤ d ∧
      d ≤ totalS w b + Real.sqrt (4/ε^2-1)*reducedT w b := by
  obtain ⟨d,h,_⟩ := least_cost hw hb he he' conv
  refine ⟨d,h,?_,h.2 (precise_upper hw hb he he' conv)⟩
  obtain ⟨hd,f,hf,err⟩ := h.1
  by_contra! bad
  have pos : 0 < 2*(1-ε) := by linarith
  have nonneg := mul_nonneg Real.pi_pos.le (show 0 ≤ reducedT w b from Real.sqrt_nonneg _)
  obtain ⟨A,hA,hgap⟩ := exists_between
    (show π*reducedT w b / Real.sqrt (2*(1-ε)) < totalS w b-d by linarith)
  have ha := lt_of_le_of_lt (div_nonneg nonneg (Real.sqrt_nonneg _)) hA
  have hit := (precise_test hw hb hd ha (by linarith)).trans
    ((approxError_le_of_feasible (feasible_unconstrained_of hf)).trans err)
  have gt := pow_lt_pow_left₀ ((div_lt_iff₀ (Real.sqrt_pos.mpr pos)).mp hA) nonneg
    (show (2:ℕ) ≠ 0 by decide)
  rw [mul_pow,mul_pow,Real.sq_sqrt pos.le] at gt
  have le := (le_div_iff₀ (show 0 < 2*A^2 by positivity)).mp
    (show 1-ε ≤ π^2*reducedT w b^2/(2*A^2) by linarith only [hit])
  linarith only [gt,le]

end PartialComposition.ProductLaw.Finite
