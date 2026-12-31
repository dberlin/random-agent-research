module

public import ArcFacets

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open Finset Real Orthant FacetWeights
variable {n : ℕ} {I : Finset (Fin (n+2))}

lemma regular_least_three (hn : 2 ≤ n) (hc : I.card = 3) {T : FacetSimplex n} (h : T.Regular) :
    IsLeast (T.faceAngles 3) (regularAngle I) := by
  refine ⟨⟨I,hc,?_⟩,?_⟩
  · rw [T.directionAngle_eq _ (by omega),T.regular_attains h]
  · rintro _ ⟨J,hj,rfl⟩
    rw [T.directionAngle_eq _ (by omega),T.regular_attains h,regularAngle_eq (hc.trans hj.symm)]

lemma strict_direction (T : FacetSimplex n) (hn : 2 ≤ n) (h : ¬T.Regular) :
    ∃ J : Finset (Fin (n+2)), J.card = 3 ∧ T.directionAngle J < regularAngle J := by
  obtain ⟨i,j,k,hij,hki,hkj,lt⟩ := T.sharp_triple hn h
  have hc : ({i,j,k} : Finset (Fin (n+2))).card = 3 := by simp [hij,hki.symm,hkj.symm]
  obtain ⟨U,hU⟩ := regular_exists n
  have w {a b} (ne : a ≠ b) : U.weights.x a b = s n := by
    have e := U.gram a b
    rw [U.normals_of_regular hU] at e
    simpa only [regular,covariance,ite_eq_right ne,neg_inj] using e
  have ref := U.direction_triple hn hij hki hkj
  rw [w hij,w hki.symm,w hkj.symm,U.directionAngle_eq _ (by omega),U.regular_attains hU] at ref
  refine ⟨_,hc,?_⟩
  apply lt_of_mul_lt_mul_left _ pi_pos.le
  linarith only [lt,ref,T.direction_triple hn hij hki hkj]

/-- Theorem 11 (global part). No derivative axiom, positive-definiteness
    extension, or auxiliary geometric comparison is assumed. -/
theorem global_three (hn : 2 ≤ n) (hc : I.card = 3) :
    IsGreatest {r : ℝ | ∃ T : FacetSimplex n, IsLeast (T.faceAngles 3) r} (regularAngle I) ∧
    ∀ T : FacetSimplex n, IsLeast (T.faceAngles 3) (regularAngle I) ↔ T.Regular := by
  have decline (T : FacetSimplex n) (h : ¬T.Regular) {r : ℝ} (e : IsLeast (T.faceAngles 3) r) :
      r < regularAngle I := by
    obtain ⟨J,hj,small⟩ := T.strict_direction hn h
    rw [regularAngle_eq (hc.trans hj.symm)]
    exact (e.2 ⟨J,hj,rfl⟩).trans_lt small
  obtain ⟨U,reg⟩ := regular_exists n
  refine ⟨⟨⟨U,regular_least_three hn hc reg⟩,?_⟩,fun T => ⟨?_,regular_least_three hn hc⟩⟩
  · rintro r ⟨T,e⟩
    by_cases h : T.Regular
    · exact (e.unique (regular_least_three hn hc h)).le
    · exact (decline T h e).le
  · intro e
    by_contra h
    exact (lt_irrefl _ (decline T h e))

end PachSelection.FacetSimplex
