module

public import WeightedVertices
import all PackingOptimum

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted
open Finset Interpolate ProductLaw FractionalPacking
open scoped Classical
variable {I : Type} {w : I → ℝ} {d : ℝ}

private lemma product_cost (S : Finset I) : Cost w (∑ i ∈ S, w i) (fun y => ∏ i ∈ S, y i) := by
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty,prod_empty]; exact Cost.const 1
  | @insert i S h ih =>
    simp only [sum_insert h,prod_insert h]
    exact (Cost.var i).mul ih

variable [Fintype I]

lemma multilinear_value (q : Cube I → ℝ) (y : I → ℝ) :
    value q y = ∑ S ∈ active q, walshCoeff q S * ∏ i ∈ S, y i := by
  calc
    _ = ∑ x, prob y x * ∑ S ∈ active q, walshCoeff q S * χ S x := by
      exact sum_congr rfl fun x _ => congrArg (prob y x * ·) (FractionalPacking.expand q x)
    _ = _ := by
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro S _
      rw [← char_value S y,value,mul_sum]
      exact sum_congr rfl fun x _ => mul_left_comm _ _ _

lemma value_vertex (q : Cube I → ℝ) (x : Cube I) : value q (vertex x) = q x := by
  exact (multilinear_value q (vertex x)).trans (FractionalPacking.expand q x).symm

/-- An exact real-polynomial realization at the intrinsic weighted cost,
    bounded on the entire real cube whenever the vertex function is bounded. -/
theorem extension_cost (hd : 0 ≤ d) {q : Cube I → ℝ} (h : HasWeightedDeg w d q) :
    Cost w d (value q) := by
  rw [funext (multilinear_value q)]
  suffices aux : ∀ T ⊆ active q,
      Cost w d (fun y => ∑ S ∈ T, walshCoeff q S * ∏ i ∈ S, y i) from aux _ Subset.rfl
  intro T
  induction T using Finset.induction_on with
  | empty => intro _; simp only [sum_empty]; exact (Cost.const 0).mono hd
  | @insert S T out ih =>
    intro sub
    have price : (∑ i ∈ S, w i) ≤ d :=
      le_of_not_gt fun bad => (mem_filter.mp (sub (mem_insert_self ..))).2 (h S bad)
    have term := (Cost.const (walshCoeff q S)).mul (product_cost (w:=w) S)
    rw [zero_add] at term
    simp only [sum_insert out]
    exact (term.mono price).add (ih ((subset_insert _ _).trans sub))

end PartialComposition.Weighted
