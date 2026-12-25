module
public import FourLower
public import FourUpper

@[expose] public section
namespace ThreePoint.Four

/-- Exact size at every budget, including a free output on a two-dimensional face. -/
theorem exact_price {I : Type} [Fintype I] {X : Rows I} (inj : Function.Injective X) (s : ℕ) :
    Fits (indicator X) s ↔ price X ≤ s := by
  refine ⟨lower inj, fun h => ?_⟩
  obtain ⟨L,pr,out,b⟩ := upper X inj
  exact ⟨L,pr,out,b.trans h⟩

#check exact_price
#print axioms exact_price
end ThreePoint.Four
