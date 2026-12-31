module

public import LiftLevels
public import Mathlib.Topology.Order.Monotone

@[expose] public section
noncomputable section
namespace PartialComposition.Pattern
open scoped RealInnerProductSpace Classical
variable {I B : Type} [Fintype I] [Fintype B]

lemma closed_products (R : Matrix (Alice I B) (Bob I B) ℝ) : IsClosed (products R) := by
  have e : products R = ⋃ d : Fin (Fintype.card (Alice I B ⊕ Bob I B) + 1), level R d.val := by
    ext p
    rw [Set.mem_iUnion]
    exact ⟨product_level,fun ⟨_,h⟩ => level_product h⟩
  rw [e]
  exact isClosed_iUnion_of_finite fun _ => level_closed _ _

/-- The infimum in the factorization norm really is a minimum over all
    finite real factorizations, including the zero matrix. -/
theorem least_product (R : Matrix (Alice I B) (Bob I B) ℝ) : IsLeast (products R) (gamma₂ R) := by
  apply (closed_products R).isLeast_csInf (finite_product R)
  refine ⟨0,?_⟩
  rintro _ ⟨_,_,_,_,_,_,a,b,_,_,rfl⟩
  exact mul_nonneg a b

/-- An attaining normalized representation with at most |X|+|Y| coordinates.
    No factorization is input to either matrix lower bound. -/
theorem gamma_attained (R : Matrix (Alice I B) (Bob I B) ℝ) :
    0 ≤ gamma₂ R ∧ ∃ d : Fin (Fintype.card (Alice I B ⊕ Bob I B) + 1),
      ∃ v : Rows (Alice I B) (Bob I B) d.val,
        ∀ x y, R x y = gamma₂ R * ⟪(v (.inl x)).val,(v (.inr y)).val⟫ := by
  obtain ⟨d,⟨p,v⟩,⟨hn,h⟩,e⟩ := product_level (least_product R).1
  change p = gamma₂ R at e
  subst p
  exact ⟨hn,d,v,h⟩

end PartialComposition.Pattern
