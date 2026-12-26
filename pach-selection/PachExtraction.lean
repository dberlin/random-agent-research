module

public import PachClosure
public import PachComplexSlice
public import PachAffineSlice
public import PachSigns
public import PachFactors
public import PachRatio

@[expose] public section

namespace PachSelection

variable {d : ℕ}

/-- A positive constant term rules out the zero-polynomial alternative after
specializing all other pairs to real values. -/
theorem stable_affine_restriction {p : GroupedPolynomial (d+1)}
    (hp : UpperStable p ∨ p = 0) {x y : Fin d → ℝ} {A B : Polynomial ℝ}
    (he : ∀ u v : ℝ, groupedEval p (Fin.cons u x) (Fin.cons v y) = A.eval v + u * B.eval v)
    (ha : 0 < A.coeff 0) : StableAffineSlice A B := by
  let point := fun u v : ℂ => Sum.elim (Fin.cons u (fun i => (x i : ℂ)))
    (Fin.cons v (fun i => (y i : ℂ)))
  have he' (u v : ℂ) : complexAt (point u v) p =
      Polynomial.aeval v A + u * Polynomial.aeval v B := complex_slice_eval he u v
  have hzero : complexAt (point 0 0) p ≠ 0 := by
    rw [he', zero_mul, add_zero]
    rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero]
    exact (map_ne_zero (algebraMap ℝ ℂ)).mpr ha.ne'
  rcases hp with hs | rfl
  · intro u v hu hv hf
    apply hzero
    apply hs.boundary_zero (x := point u v) _ ((he' u v).trans hf)
    rintro (i|i) <;> cases i using Fin.cases <;> simp [point, hu, hv]
  · exact (hzero (map_zero _)).elim

/-- Stability, signs and rank-one linearity propagate through the *actual*
coefficient operation. The zero case also propagates, in every dimension. -/
theorem groupedSlices_of_stable {p : GroupedPolynomial d} (hp : UpperStable p ∨ p = 0)
    (hn : ∀ m, 0 ≤ p.coeff m) (hl : LeftAffine p) : GroupedSlices p := by
  induction d with
  | zero => rw [GroupedSlices]; trivial
  | succ d ih =>
    rw [GroupedSlices]
    refine ⟨?_, ih ?_ (groupedStep_coeff_nonneg hn) hl.step⟩
    · intro x y hx hy
      obtain ⟨A, B, he⟩ := hl.slice x y
      obtain ⟨ha, hb, hc, hpos⟩ := groupedSlice_signs hn hx hy he
      refine ⟨A, B, he, ha, hb, hc, ?_, ?_⟩
      · intro h0
        have hs := stable_affine_restriction hp he h0
        exact stable_positive_factors A h0 (hpos h0)
          (fun _ hz => hs.aeval_ne_zero (hpos h0 0 le_rfl).ne' hz)
      · intro h0
        exact (stable_affine_restriction hp he h0).ratio_antitoneOn (hpos h0)
    · rcases hp with hs | rfl
      · exact hs.groupedStep_or_zero
      · right; simp [groupedStep, groupedHead]

end PachSelection
