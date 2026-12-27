module

public import Mathlib
public import Small

@[expose] public section

/-!
# The `d = 7` certificate for Proposition `pr:small`

Every 24-cell north-west diagram contains one of seven smaller diagrams.
The 28 unordered pairs of the latter suffice by monotonicity. The small masks
are generated in six rows but their terms are checked in dimension seven.
-/

namespace DetOrbit

section Cert

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The coverage test is independent of the rank calculations. -/
private theorem covers7 :
    (smallGen 7 24 7).all (fun b => (smallCrops 7).any (fun a => smallFits 7 a b)) = true := by
  decide +kernel

-- Keep each reduction in a separate kernel declaration. One declaration for
-- the entire triangular matrix retains all intermediate terms at once.
private theorem pair00 : smallCropOK 7 68 [6, 5, 2, 2, 2, 1] [6, 5, 2, 2, 2, 1] = true := by
  decide +kernel

private theorem pair01 : smallCropOK 7 68 [6, 5, 2, 2, 2, 1] [6, 5, 3, 1, 1, 1] = true := by
  decide +kernel

private theorem pair02 : smallCropOK 7 68 [6, 5, 2, 2, 2, 1] [6, 4, 4, 3, 0, 0] = true := by
  decide +kernel

private theorem pair03 : smallCropOK 7 68 [6, 5, 2, 2, 2, 1] [6, 3, 3, 2, 2, 1] = true := by
  decide +kernel

private theorem pair04 : smallCropOK 7 68 [6, 5, 2, 2, 2, 1] [4, 4, 4, 3, 1, 1] = true := by
  decide +kernel

private theorem pair05 : smallCropOK 7 68 [6, 5, 2, 2, 2, 1] [5, 5, 3, 2, 1, 0] = true := by
  decide +kernel

private theorem pair06 : smallCropOK 7 68 [6, 5, 2, 2, 2, 1] [5, 4, 3, 2, 2, 0] = true := by
  decide +kernel

private theorem pair11 : smallCropOK 7 68 [6, 5, 3, 1, 1, 1] [6, 5, 3, 1, 1, 1] = true := by
  decide +kernel

private theorem pair12 : smallCropOK 7 68 [6, 5, 3, 1, 1, 1] [6, 4, 4, 3, 0, 0] = true := by
  decide +kernel

private theorem pair13 : smallCropOK 7 68 [6, 5, 3, 1, 1, 1] [6, 3, 3, 2, 2, 1] = true := by
  decide +kernel

private theorem pair14 : smallCropOK 7 68 [6, 5, 3, 1, 1, 1] [4, 4, 4, 3, 1, 1] = true := by
  decide +kernel

private theorem pair15 : smallCropOK 7 68 [6, 5, 3, 1, 1, 1] [5, 5, 3, 2, 1, 0] = true := by
  decide +kernel

private theorem pair16 : smallCropOK 7 68 [6, 5, 3, 1, 1, 1] [5, 4, 3, 2, 2, 0] = true := by
  decide +kernel

private theorem pair22 : smallCropOK 7 68 [6, 4, 4, 3, 0, 0] [6, 4, 4, 3, 0, 0] = true := by
  decide +kernel

private theorem pair23 : smallCropOK 7 68 [6, 4, 4, 3, 0, 0] [6, 3, 3, 2, 2, 1] = true := by
  decide +kernel

private theorem pair24 : smallCropOK 7 68 [6, 4, 4, 3, 0, 0] [4, 4, 4, 3, 1, 1] = true := by
  decide +kernel

private theorem pair25 : smallCropOK 7 68 [6, 4, 4, 3, 0, 0] [5, 5, 3, 2, 1, 0] = true := by
  decide +kernel

private theorem pair26 : smallCropOK 7 68 [6, 4, 4, 3, 0, 0] [5, 4, 3, 2, 2, 0] = true := by
  decide +kernel

private theorem pair33 : smallCropOK 7 68 [6, 3, 3, 2, 2, 1] [6, 3, 3, 2, 2, 1] = true := by
  decide +kernel

private theorem pair34 : smallCropOK 7 68 [6, 3, 3, 2, 2, 1] [4, 4, 4, 3, 1, 1] = true := by
  decide +kernel

private theorem pair35 : smallCropOK 7 68 [6, 3, 3, 2, 2, 1] [5, 5, 3, 2, 1, 0] = true := by
  decide +kernel

private theorem pair36 : smallCropOK 7 68 [6, 3, 3, 2, 2, 1] [5, 4, 3, 2, 2, 0] = true := by
  decide +kernel

private theorem pair44 : smallCropOK 7 68 [4, 4, 4, 3, 1, 1] [4, 4, 4, 3, 1, 1] = true := by
  decide +kernel

private theorem pair45 : smallCropOK 7 68 [4, 4, 4, 3, 1, 1] [5, 5, 3, 2, 1, 0] = true := by
  decide +kernel

private theorem pair46 : smallCropOK 7 68 [4, 4, 4, 3, 1, 1] [5, 4, 3, 2, 2, 0] = true := by
  decide +kernel

private theorem pair55 : smallCropOK 7 68 [5, 5, 3, 2, 1, 0] [5, 5, 3, 2, 1, 0] = true := by
  decide +kernel

private theorem pair56 : smallCropOK 7 68 [5, 5, 3, 2, 1, 0] [5, 4, 3, 2, 2, 0] = true := by
  decide +kernel

private theorem pair66 : smallCropOK 7 68 [5, 4, 3, 2, 2, 0] [5, 4, 3, 2, 2, 0] = true := by
  decide +kernel
private theorem pairs7 : smallPairs (smallCropOK 7 68) (smallCrops 7) = true := by
  simp only [smallCrops, smallPairs, List.all_cons, List.all_nil,
    pair00, pair01, pair02, pair03, pair04, pair05, pair06,
    pair11, pair12, pair13, pair14, pair15, pair16,
    pair22, pair23, pair24, pair25, pair26,
    pair33, pair34, pair35, pair36,
    pair44, pair45, pair46,
    pair55, pair56,
    pair66, Bool.and_true]

theorem small_cert_7 : smallAllOK 7 68 = true := by
  rw [smallAllOK, Bool.and_eq_true]
  exact ⟨covers7, pairs7⟩

end Cert

/-- **Lower half of Proposition `pr:small` at `d = 7`.**  Over an infinite field, every pair of
subspaces `U`, `V` of dimension `⌊7²/2⌋ = 24` has `R_{Det_7}(U, V) ≥ 68`. -/
theorem small_lower_7 {K : Type*} [Field K] [Infinite K]
    {U V : Submodule K (Fin 7 × Fin 7 → K)}
    (hU : Module.finrank K U = 7 * 7 / 2) (hV : Module.finrank K V = 7 * 7 / 2)
    {w : ℕ} (h : CutLE (detPoly K 7) U V w) : 68 ≤ w :=
  small_lower_of_cert small_cert_7 hU hV h

/-- **Proposition `pr:small` at `d = 7`, consequence for ROABPs.**  Every ROABP as in Theorem
`th:main` computing `Det_7(ρ(Ax + b))` has width at least `μ₇ = 68`. -/
theorem small_bound_7 {F : Type*} [Field F] {p n w : ℕ}
    (H : Roabp F ((Fin 7 × Fin 7) ⊕ Fin p) n w)
    (A : Matrix ((Fin 7 × Fin 7) ⊕ Fin p) ((Fin 7 × Fin 7) ⊕ Fin p) F) (hA : IsUnit A)
    (b : (Fin 7 × Fin 7) ⊕ Fin p → F)
    (hH : H.eval = MvPolynomial.aeval
      (fun ij => ∑ s, MvPolynomial.C (A (Sum.inl ij) s) * MvPolynomial.X s +
        MvPolynomial.C (b (Sum.inl ij))) (detPoly F 7)) :
    68 ≤ w :=
  small_bound_of_cert small_cert_7 H A hA b hH

end DetOrbit
