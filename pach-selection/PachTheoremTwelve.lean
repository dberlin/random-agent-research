module

public import PachLargestMinimum

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open FacetWeights Finset
variable {n q : ℕ} (T : FacetSimplex n)
local notation "ι" => Fin (n+2)

/-- The exact minimizers, including ties. The indices in `I` are the
facets cutting out the face; its vertices are those in `Iᶜ`. -/
theorem Parameters.minimizer_iff {T : FacetSimplex n} (P : T.Parameters) {I : Finset ι}
    (hq : 2 ≤ I.card) (hc : I.card ≤ n+1) :
    (∀ J : Finset ι, J.card = I.card → T.internalAngle I ≤ T.internalAngle J) ↔ P.largest I :=
  ⟨P.minimum_implies_largest (by omega) hq,fun h _ hj => Parameters.largest_minimizes h (by omega) hq hj⟩

/-- Theorem 12, with `k=n+1`. Expressing the minimum as an attained
least value covers all face dimensions including the vertex case. -/
theorem theorem12 (ho : T.Orthocentric) (hq : 2 ≤ q) (hk : q ≤ n+1) :
    ∃ (P : T.Parameters) (I : Finset ι), I.card = q ∧ P.largest I ∧
      IsLeast {r : ℝ | ∃ J : Finset ι, J.card = q ∧ T.internalAngle J = r} (T.internalAngle I) ∧
      T.internalAngle I ≤ regularAngle I ∧ (T.internalAngle I = regularAngle I ↔ T.Regular) := by
  obtain ⟨P⟩ := T.parameters_of_orthocentric ho
  obtain ⟨I,hc,hl⟩ := P.largest_exists hk
  have hm := (P.minimizer_iff (I := I) (by omega) (by omega)).mpr hl
  refine ⟨P,I,hc,hl,⟨⟨I,hc,rfl⟩,?_⟩,?_⟩
  · rintro _ ⟨J,hJ,rfl⟩
    exact hm J (hJ.trans hc.symm)
  · by_cases hr : T.Regular
    · exact ⟨(T.regular_attains hr I).le,iff_of_true (T.regular_attains hr I) hr⟩
    have hlt := Parameters.largest_strict hl (by omega) (by omega) hr
    exact ⟨hlt.le,iff_of_false hlt.ne hr⟩

/-- The scalar minimum and benchmark used by the other angle theorems. -/
theorem orthocentric_minimum (ho : T.Orthocentric) (hq : 2 ≤ q) (hn : q ≤ n) :
    T.minimumAngle hn ≤ benchmark hn ∧ (T.minimumAngle hn = benchmark hn ↔ T.Regular) := by
  obtain ⟨_,I,hc,_,hm,hb,he⟩ := T.theorem12 ho hq (by omega)
  obtain ⟨J,hj,hJ⟩ := T.minimum_attained hn
  have h : T.minimumAngle hn = T.internalAngle I := le_antisymm (T.minimum_le hn hc) (hm.2 ⟨J,hj,hJ⟩)
  rw [h,benchmark_eq hn hc]
  exact ⟨hb,he⟩

end PachSelection.FacetSimplex
