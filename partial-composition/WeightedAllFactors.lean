module
public import WeightedExterior

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted.Rotation
open scoped InnerProductSpace

private theorem swap_overlap (x y : ℝ) (b : Bool) :
    overlap y x b (!b) = -overlap x y b (!b) := by
  cases b <;> simp [overlap, row, sgn] <;> ring

/-- Partition into the central square, exterior rows, and the remaining exterior
columns. No division by the difference of the arguments is needed. -/
theorem all_factors {I : Type} [Fintype I] (a : I → ℝ) :
    ∃ H : Room, ∃ P Q : I → H.E,
      (∀ i, ‖P i‖^2 ≤ 1158) ∧ (∀ i, ‖Q i‖^2 ≤ 1158) ∧
      ∀ i j b, overlap (a i) (a j) b (!b) = (a i-a j) * (-sgn b) * ⟪P i, Q j⟫_ℝ := by
  let c (i : I) := if 1 < |a i| then 0 else a i
  have unit (i : I) : |c i| ≤ 1 := by
    unfold c
    split
    · norm_num
    · exact le_of_not_gt ‹_›
  obtain ⟨H,P,Q,hP,hQ,central⟩ := factors c unit
  obtain ⟨G,U,V,hU,hV,outer⟩ := exterior a
  let L (i : I) := WithLp.toLp 2 (if 1 < |a i| then 0 else P i,
    WithLp.toLp 2 (U i, if 1 < |a i| then 0 else V i))
  let R (i : I) := WithLp.toLp 2 (if 1 < |a i| then 0 else Q i,
    WithLp.toLp 2 (V i, U i))
  refine ⟨{ E := WithLp 2 (H.E × WithLp 2 (G.E × G.E)) }, L, R, ?_, ?_, ?_⟩
  · intro i
    rw [← real_inner_self_eq_norm_sq]
    simp only [L, WithLp.prod_inner_apply, real_inner_self_eq_norm_sq]
    split_ifs
    · rw [norm_zero, norm_zero]; linarith [hU i]
    · linarith [hP i, hU i, hV i]
  · intro i
    rw [← real_inner_self_eq_norm_sq]
    simp only [R, WithLp.prod_inner_apply, real_inner_self_eq_norm_sq]
    split_ifs
    · rw [norm_zero]; linarith [hU i, hV i]
    · linarith [hQ i, hU i, hV i]
  · intro i j b
    have rev := outer j i b
    rw [swap_overlap, real_inner_comm (V i) (U j)] at rev
    simp only [L, R, WithLp.prod_inner_apply, mul_add, ← outer i j b]
    by_cases hi : 1 < |a i|
    · simp [hi]
    by_cases hj : 1 < |a j|
    · simp [hi, hj] at rev ⊢
      linarith
    · have mid := central i j b
      simp only [c, ite_eq_right hi, ite_eq_right hj] at mid rev ⊢
      linarith

#check all_factors
#print axioms all_factors
end PartialComposition.Weighted.Rotation
