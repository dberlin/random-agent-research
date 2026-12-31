module

public import PachTheoremTwelve
public import PachAngleTheorem

@[expose] public section
namespace PachSelection.FacetSimplex
open Finset FacetWeights
variable {n q : ℕ} (T : FacetSimplex n)

/-- The centroid of a regular simplex lies on each altitude. -/
theorem regular_orthocentric (h : T.Regular) : T.Orthocentric := by
  obtain ⟨r,_,hr⟩ := h
  refine ⟨((n:ℝ)+2)⁻¹ • (∑ a, T.v a),?_⟩
  intro i j k hij hik
  let e := T.v j - T.v k
  have normal : T.u i ⬝ᵥ e = 0 := by
    unfold e
    rw [dotProduct_sub,T.on_facet i j hij,T.on_facet i k hik,sub_self]
  have hdot := congrArg (fun z => z ⬝ᵥ e) (T.radial_normal hr i)
  simp only [smul_dotProduct,smul_eq_mul,normal,mul_zero] at hdot
  have z := (mul_eq_zero.mp hdot).resolve_left (T.height_pos i).ne'
  simp only [radial,sum_dotProduct,sub_dotProduct] at z
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,
    Nat.cast_ofNat] at z
  change (T.v i - ((n:ℝ)+2)⁻¹ • (∑ a, T.v a)) ⬝ᵥ e = 0
  rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,sum_dotProduct,sub_eq_zero.mp z,
    inv_mul_cancel_left₀ (by positivity),sub_self]

/-- The comparison on `faceAngles` includes the vertex case q=n+1.
    The minimizing face is cut out by the complement of the largest parameters. -/
theorem orthocentric_faces (ho : T.Orthocentric) (hq : 2 ≤ q) (hk : q ≤ n+1) :
    ∃ (P : T.Parameters) (I : Finset (Fin (n+2))), I.card = q ∧ P.largest I ∧
      IsLeast (T.faceAngles q) (T.directionAngle I) ∧
      T.directionAngle I ≤ regularAngle I ∧ (T.directionAngle I = regularAngle I ↔ T.Regular) := by
  obtain ⟨P,I,hc,hl,hm,le,eq⟩ := T.theorem12 ho hq hk
  refine ⟨P,I,hc,hl,⟨⟨I,hc,rfl⟩,?_⟩,?_⟩
  · rintro _ ⟨J,hJ,rfl⟩
    rw [T.directionAngle_eq I (by omega),T.directionAngle_eq J (by omega)]
    exact hm.2 ⟨J,hJ,rfl⟩
  · rw [T.directionAngle_eq I (by omega)]
    exact ⟨le,eq⟩

/-- Any reference face of the requested codimension gives the same sharp
    value. No Plackett assumption or sign condition on the parameters. -/
theorem orthocentric_attainment (J : Finset (Fin (n+2))) (hq : 2 ≤ J.card) (hk : J.card ≤ n+1) :
    IsGreatest {r : ℝ | ∃ S : FacetSimplex n, S.Orthocentric ∧ IsLeast (S.faceAngles J.card) r}
      (regularAngle J) ∧
    ∀ S : FacetSimplex n, S.Orthocentric →
      (IsLeast (S.faceAngles J.card) (regularAngle J) ↔ S.Regular) := by
  have attains (S : FacetSimplex n) (hr : S.Regular) : IsLeast (S.faceAngles J.card) (regularAngle J) := by
    refine ⟨⟨J,rfl,(S.directionAngle_eq J (by omega)).trans (S.regular_attains hr J)⟩,?_⟩
    rintro _ ⟨I,hi,rfl⟩
    rw [S.directionAngle_eq I (by omega),S.regular_attains hr I,regularAngle_eq hi]
  obtain ⟨U,hu⟩ := regular_exists n
  refine ⟨⟨⟨U,U.regular_orthocentric hu,attains U hu⟩,?_⟩,fun S hs => ⟨?_,attains S⟩⟩
  · rintro r ⟨S,hs,m⟩
    obtain ⟨_,I,hi,_,least,le,_⟩ := S.orthocentric_faces hs hq hk
    exact (m.unique least).trans_le (le.trans_eq (regularAngle_eq hi))
  · intro m
    obtain ⟨_,I,hi,_,least,_,eq⟩ := S.orthocentric_faces hs hq hk
    exact eq.mp ((least.unique m).trans (regularAngle_eq hi).symm)

end PachSelection.FacetSimplex
