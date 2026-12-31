module

public import TiltComplement

@[expose] public section
noncomputable section
namespace PartialComposition.ProductLaw.Tilt
variable {I : Type} [Fintype I] {w b : I → ℝ} {d D : ℝ}

/-- Testing a feasible approximation against a maximizing parity test. -/
theorem capacity_test (hd : 0 ≤ d) (hs : d+D < totalW w) :
    capacity w b D ≤ approxError .unconstrained w b d := by
  obtain ⟨g,⟨bound,deg⟩,eq⟩ := (maximum w b D).1
  rw [← eq]
  exact approxError_ge_of_parity_test hd hs bound deg

/-- The supremum in the finite duality statement is attained, even
    though the permissible complementary cutoffs are an open ray. -/
theorem equality (w b : I → ℝ) (hd : 0 ≤ d) :
    IsGreatest {c : ℝ | ∃ D, d+D < totalW w ∧ capacity w b D = c}
      (approxError .unconstrained w b d) := by
  obtain ⟨D,hs,lo⟩ := dual w b d
  refine ⟨⟨D,hs,(capacity_test hd hs).antisymm lo⟩,?_⟩
  rintro _ ⟨r,hr,rfl⟩
  exact capacity_test hd hr

end PartialComposition.ProductLaw.Tilt
