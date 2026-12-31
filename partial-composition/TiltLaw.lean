module

public import TiltMaximum
public import TiltLower

@[expose] public section
noncomputable section
namespace PartialComposition.ProductLaw.Tilt
open Real
variable {I : Type} [Fintype I] {w b : I → ℝ} {t A : ℝ}

/-- Equation (lawtilt), including clipped and deterministic signs.
    Both extremal correlations use the same underlying product law. -/
theorem lawtilt (hw : ∀ i, 0 < w i) (hn : ∀ i, 0 ≤ b i) (hb : ∀ i, b i ≤ 1)
    (ht : 0 ≤ t) (ha : 0 < A) (D : ℝ) :
    capacity w b D ≤ exp (t*D)*scale w b t ∧
    exp (t*(center w b t-A))*scale w b t*(1-π^2*spread w b t/(2*A^2)) ≤
      capacity w b (center w b t+A) := by
  obtain ⟨g,bound,deg,test⟩ := lower hw hn hb ht ha
  refine ⟨upper_capacity hw (fun i => ?_) ht D,
    test.trans ((maximum _ _ _).2 ⟨g,⟨bound,deg⟩,rfl⟩)⟩
  rw [abs_of_nonneg (hn i)]
  exact hb i

end PartialComposition.ProductLaw.Tilt
