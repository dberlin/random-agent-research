module

public import SignedChange
public import SignedExit
public import SignedRow

@[expose] public section

namespace SphericalCovering.SignedExit

open MeasureTheory Module ProbabilityTheory FrameProbability FrameBudget SignedTangent SignedCentroid
open scoped RealInnerProductSpace

noncomputable section

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {n : ℕ}
  {B : I → Basis (Fin n) ℝ E} {F : I → Chamber (Fin n) E} {u : E} {t q₀ β : ℝ}

omit [BorelSpace E] [FiniteDimensional ℝ E] in
theorem relative_integrable {μ : Measure E} [IsProbabilityMeasure μ]
    {b : Basis (Fin n) ℝ E} {i : Fin n} {q : E → ℝ}
    (law : AxialLaw μ b i t q₀ q) (hpos : 0 < μ.real (basisInterior b)) (hq : 0 < q₀) :
    IntegrableOn (rel q₀ q) (basisInterior b) μ := by
  have hfree : 0 < μ.real (basisFreed b i) := hpos.trans_le
    (measureReal_mono (show basisInterior b ⊆ basisFreed b i from fun _ hx j _ => hx j))
  have hc := law.cancel Set.univ MeasurableSet.univ (by intro x a; simp) (by intro x a ha; simp)
  rw [law.test Set.univ MeasurableSet.univ (by intro x a; simp) (by intro x a ha; simp),
    Set.inter_univ, Set.inter_univ] at hc
  have hi : IntegrableOn (fun x => q₀ / q x) (basisInterior b) μ :=
    Integrable.of_integral_ne_zero (hc.trans_ne (mul_pos hq hfree).ne')
  exact hi.sub (integrable_const (1 : ℝ))

/-- No free relative errors or tangents are required in the signed test. -/
def gaussianExitData (hn : 3 < (n:ℝ)) (ht : t ∈ band n) (ht0 : 0 ≤ t)
    (hu : ‖u‖ = 1) (hq : 0 < q₀) (hcap : q₀ = (stdGaussian E).real (hit (t/Real.sqrt n) u))
    (hv : ∀ c, (F c).v = ⇑(B c)) (hs : ∀ c, AngularLoss.Signed (SignedSurvival.matrix (B c)) 1)
    (hprod : (n:ℝ)/(n-1) ≤ (2-1/β)*H n t*L n t) :
    ExitData (stdGaussian E) B F (t/Real.sqrt n) q₀ (H n t) (L n t) (C n t) β := by
  let Q := fun c => Axial.gaussianCompletion (B c)
  let x := fun c => SignedCutoff.cutoff (B c)
  let l := fun c => chamberL (B c)
  have hn' : 0 < (n : ℝ) := by linarith
  have hn₁ : 1 < (n : ℝ) := by linarith
  have hu' (c i) : ‖B c i‖ = 1 := by rw [← hv c]; exact (F c).unit i
  have hp (c) : 0 < weights (stdGaussian E) B c := (chamber_integral (hs c) hn').1
  have law (c i) : AxialLaw (stdGaussian E) (B c) i (t/Real.sqrt n) q₀ (Q c i) := by
    rw [hcap]
    exact Axial.gaussian_axialLaw _ _ (by exact_mod_cast hn₁) (hu' c i) hu _
  have hq' (c i) (w : E) (_ : w ∈ basisInterior (B c)) :
      discrepancy q₀ Q c i w = e n t (x c i w) := by
    rw [hcap]
    exact SignedCutoff.relative_eq hn ht hu (B c) i (hu' c i) w
  have hH (c i) : rawRow (stdGaussian E) B (fun c i w => H n (x c i w)) c i =
      weights (stdGaussian E) B c * axialMean (F c) (l c) i := by
    rw [axialMean, centroid_eq (hv c), hv c]
    exact (SignedRow.H_row (B c) i hn (hu' c i)).2.trans (row_axial (hs c) hn' i)
  have hL (c i) : rawRow (stdGaussian E) B (fun c i w => L n (x c i w)) c i =
      weights (stdGaussian E) B c * l c i :=
    (SignedRow.L_row (B c) i hn (hu' c i)).2.trans (row_coefficient (hs c) hn' i)
  let ray := exitMoments hn ht ht0 x Q l (fun c i w _ => SignedCutoff.cutoff_mem (B c) i w)
    hq' hp (fun c i => relative_integrable (law c i) (hp c) hq)
    (fun c i => (SignedRow.H_row (B c) i hn (hu' c i)).1)
    (fun c i => (SignedRow.L_row (B c) i hn (hu' c i)).1) hH hL
    (fun c => centroid_norm (hv c) (hs c) hn')
    (fun c i => (chamber_product (hv c) (hs c) hn₁ i).trans hprod)
  exact ⟨ray, law⟩

end
end SphericalCovering.SignedExit
