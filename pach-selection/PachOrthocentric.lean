module

public import PachFacetRegular

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open Finset Orthant
variable {n : ℕ} (T : FacetSimplex n)
local notation "ι" => Fin (n+2)
local notation "E" => Fin (n+1) → ℝ

/-- The altitudes concur: the displacement from a single point to each
vertex is orthogonal to every edge in the opposite facet. -/
def Orthocentric : Prop := ∃ o : E, ∀ i j k : ι, i ≠ j → i ≠ k →
  (T.v i-o) ⬝ᵥ (T.v j-T.v k) = 0

/-- Parameters derived from an actual orthocenter, including the common
off-diagonal inner product. They need not all be positive. -/
structure Parameters where
  o : E
  c : ℝ
  a : ι → ℝ
  gram : ∀ i j, (T.v i-o) ⬝ᵥ (T.v j-o) = c + if i = j then a i else 0

theorem parameters_of_orthocentric (h : T.Orthocentric) : Nonempty T.Parameters := by
  obtain ⟨o,ho⟩ := h
  let v (i : ι) := T.v i-o
  have hrow (i j k : ι) (hij : i ≠ j) (hik : i ≠ k) : v i ⬝ᵥ v j = v i ⬝ᵥ v k := by
    rw [← sub_eq_zero,← dotProduct_sub]
    unfold v
    rw [sub_sub_sub_cancel_right]
    exact ho i j k hij hik
  let c := v 0 ⬝ᵥ v 1
  have hc (i j : ι) (hij : i ≠ j) : v i ⬝ᵥ v j = c := by
    by_cases hi : i = 0
    · subst i; exact hrow 0 j 1 hij (by simp)
    rw [hrow i j 0 hij hi,dotProduct_comm]
    exact hrow 0 i 1 (Ne.symm hi) (by simp)
  refine ⟨⟨o,c,fun i => v i ⬝ᵥ v i-c,?_⟩⟩
  intro i j
  by_cases he : i = j
  · subst j; rw [ite_eq_left rfl]; unfold v; ring
  · rw [ite_eq_right he,add_zero]; exact hc i j he

lemma vertex_distinct {i j : ι} (hij : i ≠ j) : T.v i ≠ T.v j := by
  intro he
  have h := T.strict i
  rw [he,T.on_facet i j hij] at h
  exact lt_irrefl _ h

namespace Parameters
variable {T : FacetSimplex n} (P : T.Parameters)

def v (i : ι) := T.v i-P.o

lemma v_gram (i j : ι) : P.v i ⬝ᵥ P.v j = P.c + if i = j then P.a i else 0 := P.gram i j

lemma length_sq {i j : ι} (hij : i ≠ j) :
    (T.v i-T.v j) ⬝ᵥ (T.v i-T.v j) = P.a i+P.a j := by
  rw [show T.v i-T.v j = P.v i-P.v j by unfold v; abel,sub_dotProduct,dotProduct_sub,
    dotProduct_sub,P.v_gram,P.v_gram,P.v_gram,P.v_gram,ite_eq_right hij,ite_eq_right hij.symm,
    ite_eq_left rfl,ite_eq_left rfl]
  ring

lemma pair_pos {i j : ι} (hij : i ≠ j) : 0 < P.a i+P.a j := by
  rw [← P.length_sq hij]
  exact lt_of_le_of_ne (sum_nonneg fun _ _ => mul_self_nonneg _) (Ne.symm fun h =>
    sub_ne_zero.mpr (T.vertex_distinct hij) (dotProduct_self_eq_zero.mp h))

lemma positive_other {i j : ι} (hi : P.a i ≤ 0) (hij : i ≠ j) : 0 < P.a j := by
  linarith only [P.pair_pos hij,hi]

lemma regular_of_constant {r : ℝ} (h : ∀ i, P.a i = r) : T.Regular := by
  have he : (0:ι) ≠ 1 := by simp
  refine ⟨r+r,by simpa only [h] using P.pair_pos he,fun i j hij => ?_⟩
  rw [P.length_sq hij,h,h]

/-- The omitted vertex set `I` indexes the defining facets. The remaining
vertices form the face; all of their parameters dominate all omitted ones. -/
def largest (I : Finset ι) := ∀ i ∈ I, ∀ j ∉ I, P.a i ≤ P.a j

lemma largest_positive {I : Finset ι} (hI : I.Nonempty) (h : P.largest I) {j : ι} (hj : j ∉ I) :
    0 < P.a j := by
  obtain ⟨i,hi⟩ := hI
  have hij : i ≠ j := fun e => hj (e ▸ hi)
  linarith only [P.pair_pos hij,h i hi j hj]

end Parameters
end PachSelection.FacetSimplex
