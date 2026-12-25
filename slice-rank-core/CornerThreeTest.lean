module

public import CornerLocateSystem
public import MultiAxisTests

@[expose] public section
noncomputable section
namespace SliceCore.Corner.Locate.Three
open Classical Finset Module MvPolynomial Block Block.Joint Block.MultiAxis

variable {K A : Type} [Field K] [Fintype A] {L : A → Type} [∀ a, Fintype (L a)]
  {d r : ℕ}

abbrev Params {A : Type} (L : A → Type) (r : ℕ) := Cube A r ⊕ Param L (Fin r)

/-- Use the core and the axis factors as independent polynomial parameters. -/
def test (K : Type) [Field K] (L : A → Type) [∀ a, Fintype (L a)] (r : ℕ) :
    (Point L → K) →ₗ[K] MvPolynomial (Params L r) K where
  toFun v := ∑ x, (∑ y : Cube A r, X (.inl y) * ∏ a, X (.inr ⟨a,y a,x a⟩)) * C (v x)
  map_add' _ _ := by simp [mul_add,sum_add_distrib]
  map_smul' t v := by simp [smul_eq_C_mul,mul_sum,mul_left_comm (C t)]

theorem eval_test (p : Params L r → K) (v : Point L → K) :
    eval p (test K L r v) = MultiAxis.pair
      (tucker (X := L) (fun y => p (.inl y)) (fun u => p (.inr u))) v := by
  simp [test,MultiAxis.pair,tucker,entry]

omit [Fintype A] [∀ a, Fintype (L a)] in
private theorem zero_term (g : Generator L K) : ∃ u : g.Coeff, ∀ x, g.term u x = 0 := by
  cases g with
  | fixed g => exact ⟨(0 : K),fun _ => zero_mul _⟩
  | free a g => exact ⟨fun _ => (0 : K),fun _ => zero_mul _⟩

/-- It suffices to embed the projected local span in the sum of the generator
spaces; equality is not needed since density works for independent subfamilies. -/
theorem dense [Infinite K] (U : Submodule K (Point L → K)) (G : Fin d → Generator L K)
    (sub : ∀ w, U ≤ MultiAxis.space G w) :
    ∃ S : Fin (finrank K U) → Point L → K, Submodule.span K (Set.range S) = U ∧
      ∀ w ∉ U, DenseExtra (test K L (max 1 d)) S w := by
  let B := Module.finBasis K U
  let S := U.subtype ∘ B
  have sp : Submodule.span K (Set.range S) = U := by
    rw [show Set.range S = U.subtype '' Set.range B from Set.range_comp _ _,
      ← Submodule.map_span,B.span_eq,Submodule.map_subtype_top]
  refine ⟨S,sp,fun w hw p hp => ?_⟩
  let V (i : Option (Fin (finrank K U))) := i.elim w S
  have ind : LinearIndependent K V := linearIndependent_option.mpr
    ⟨B.linearIndependent.map' U.subtype (LinearMap.ker_eq_bot.mpr U.subtype_injective),
      show w ∉ Submodule.span K (Set.range S) by rwa [sp]⟩
  have sparse : Sparse V d := by
    refine ⟨G,w,?_⟩
    rintro (_ | i)
    · choose u hu using fun j => zero_term (G j)
      exact ⟨u,1,fun x => by simp [V,hu]⟩
    · exact sub w (B i).property
  obtain ⟨c,u,h⟩ := tucker_density V ind sparse (le_max_right 1 d) (by omega) p hp
  refine ⟨Sum.elim c u,?_⟩
  simp only [eval_test]
  exact h

omit [Fintype A] [∀ a, Fintype (L a)] in
/-- A single generator term belongs to the sum, including with a dependent
coefficient type varying from generator to generator. -/
theorem term_mem (G : Fin d → Generator L K) (w : Point L → K) (i : Fin d)
    (u : (G i).Coeff) : (G i).term u ∈ MultiAxis.space G w := by
  choose z hz using fun j => zero_term (G j)
  refine ⟨Function.update z i u,0,fun x => ?_⟩
  rw [zero_mul,zero_add,sum_eq_single_of_mem i (mem_univ _),Function.update_self]
  intro j _ ne
  rw [Function.update_of_ne ne,hz]

#check eval_test
#print axioms eval_test
#check dense
#print axioms dense
#check term_mem
#print axioms term_mem
end SliceCore.Corner.Locate.Three
