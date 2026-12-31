module

public import PachTetrahedral

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open Real Finset Orthant FacetWeights

/-- The tetrahedral vertex comparison by the signed triple formula. No
vertex-product or log-concavity input is needed at this endpoint. -/
theorem tetra_strict (T : FacetSimplex 2) (hP : Plackett (Fin (2+2))) (hn : ¬T.Regular) :
    ∃ I : Finset (Fin (2+2)), I.card = 3 ∧ T.directionAngle I < regularAngle I := by
  let F := T.weights
  obtain ⟨i,j,hij,hr,hs⟩ := F.tetra_pair (T.nonflat hn)
  obtain ⟨hr',k,hki,hkj,hbc⟩ := F.third_weighted (by decide) hij
  let r := F.w i+F.w j
  let y := r*(1-F.x i j)/(1-r)/2
  have hd : 0 < 1-r := sub_pos.mpr hr'
  have hy : (1-r)*(2*y) = r*(1-F.x i j) := by unfold y; field_simp
  have hbc' : 2*y ≤ F.x i k+F.x j k := by unfold y r; linarith only [hbc]
  obtain ⟨hx,hx'⟩ := T.normal_range (by decide) hij
  have he := tetra_arc hx hx' (T.normal_range (by decide) hki.symm).2
    (T.normal_range (by decide) hkj.symm).2 hr hr' hs hy hbc'
  have hc : ({i,j,k} : Finset (Fin (2+2))).card = 3 := by simp [hij,hki.symm,hkj.symm]
  obtain ⟨U,hU⟩ := regular_exists 2
  have hp : Positive {i,j,k} (regular 2) := by
    rw [show regular 2 = U.weights.covariance by funext p q; rw [U.gram,U.normals_of_regular hU]]
    exact U.gram_positive _ (by omega)
  have h₁ := Orthant.triple_identity hP hij hki hkj hp (by simp [regular]) regular_symm
  have h₂ := Orthant.triple_identity hP hij hki hkj (T.gram_positive _ (by omega))
    (by simp [covariance]) T.weights.covariance_symm
  refine ⟨_,hc,?_⟩
  rw [T.directionAngle_eq _ (by omega),T.internalAngle_eq,angle,regularAngle]
  simp only [regular,covariance,ite_eq_right hij,ite_eq_right hki.symm,ite_eq_right hkj.symm,
    arcsin_neg,show s 2 = 1/3 by norm_num [s]] at h₁ h₂ ⊢
  apply lt_of_mul_lt_mul_left _ pi_pos.le
  linarith only [h₁,h₂,he]

lemma tetra_regular (T : FacetSimplex 2) (hr : T.Regular) {I : Finset (Fin (2+2))} (hc : I.card = 3) :
    IsLeast (T.faceAngles 3) (regularAngle I) := by
  refine ⟨⟨I,hc,?_⟩,?_⟩
  · rw [T.directionAngle_eq _ (by omega),T.regular_attains hr]
  · rintro _ ⟨J,hj,rfl⟩
    rw [T.directionAngle_eq _ (by omega),T.regular_attains hr,regularAngle_eq (hc.trans hj.symm)]

lemma tetra_maximin (hP : Plackett (Fin (2+2))) {I : Finset (Fin (2+2))} (hc : I.card = 3) :
    IsGreatest {r : ℝ | ∃ T : FacetSimplex 2, IsLeast (T.faceAngles 3) r} (regularAngle I) ∧
    ∀ T : FacetSimplex 2, IsLeast (T.faceAngles 3) (regularAngle I) ↔ T.Regular := by
  obtain ⟨U,hu⟩ := regular_exists 2
  have he (T : FacetSimplex 2) (hn : ¬T.Regular) {r : ℝ} (hr : IsLeast (T.faceAngles 3) r) :
      r < regularAngle I := by
    obtain ⟨J,hj,h⟩ := T.tetra_strict hP hn
    rw [regularAngle_eq (hc.trans hj.symm)]
    exact (hr.2 ⟨J,hj,rfl⟩).trans_lt h
  refine ⟨⟨⟨U,U.tetra_regular hu hc⟩,?_⟩,fun T => ⟨fun ht => ?_,fun h => T.tetra_regular h hc⟩⟩
  · rintro r ⟨T,ht⟩
    by_cases hr : T.Regular
    · exact (ht.unique (T.tetra_regular hr hc)).le
    · exact (he T hr ht).le
  · by_contra hr
    exact (lt_irrefl _ (he T hr ht))

/-- Theorem 11, global part in every ambient dimension at least three.
The regular comparator is the angle at any three labelled facets. -/
theorem theorem11_global {n : ℕ} (hP : Plackett (Fin (n+2))) (hn : 2 ≤ n)
    {I : Finset (Fin (n+2))} (hc : I.card = 3) :
    IsGreatest {r : ℝ | ∃ T : FacetSimplex n, IsLeast (T.faceAngles 3) r} (regularAngle I) ∧
    ∀ T : FacetSimplex n, IsLeast (T.faceAngles 3) (regularAngle I) ↔ T.Regular := by
  rcases hn.eq_or_lt with h|h
  · subst n; exact tetra_maximin hP hc
  · rw [← benchmark_eq (show 3 ≤ n by omega) hc]
    exact three_maximin hP (by omega)

end PachSelection.FacetSimplex
