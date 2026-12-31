module

public import DisjunctionStar
public import WeightedComposition

@[expose] public section
noncomputable section
namespace PartialComposition.Unbounded.TotalOr
open Finset Weighted Real
open scoped Classical InnerProductSpace
variable {n : ℕ}

lemma positive_at (w : Fin n → ℝ) (pos : ∀ i, 0 < w i) (j : Fin n) :
    0 < euclidean w := by
  have h : w j ^ 2 ≤ ∑ i, w i ^ 2 := single_le_sum (fun i _ => sq_nonneg (w i)) (mem_univ j)
  exact sqrt_pos.mpr ((sq_pos_of_pos (pos j)).trans_le h)

lemma one_at {x : Cube (Fin n)} (h : problem n x = some true) : ∃ j, x j = true :=
  of_decide_eq_true (Option.some.inj h)

private def focus (w : Fin n → ℝ) (x : Cube (Fin n)) (i : Fin n) : ℝ :=
  if h : ∃ j, x j = true then
    if i = h.choose then (√(w i/euclidean w))⁻¹ else 0
  else 0

/-- The negative row pays all coordinates, and each positive column
    pays only for a true coordinate, with their exact geometric scaling. -/
theorem vectors (w : Fin n → ℝ) (pos : ∀ i, 0 < w i) : HasWitness w
    {x | problem n x = some false} {x | problem n x = some true} (euclidean w) := by
  by_cases live : Nonempty (Fin n)
  · obtain ⟨j⟩ := live
    have hp := positive_at w pos j
    have sq : (euclidean w)^2 = ∑ i, w i^2 := sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
    have piece (i : Fin n) : 0 < w i/euclidean w := div_pos (pos i) hp
    refine ⟨{ E := ℝ },fun _ i => √(w i/euclidean w),focus w,?_,?_,?_⟩
    · intro x _
      simp only [Real.norm_eq_abs,sq_abs,sq_sqrt (piece _).le,← mul_div_assoc,
        ← sum_div,← pow_two,← sq]
      rw [pow_two,mul_div_cancel_right₀ _ hp.ne']
    · intro x hx
      have h := one_at hx
      rw [sum_eq_single_of_mem h.choose (mem_univ _)]
      · simp only [focus,dite_eq_left h,ite_true,Real.norm_eq_abs,sq_abs,inv_pow,
          sq_sqrt (piece _).le,inv_div]
        rw [← mul_div_assoc,mul_comm,mul_div_cancel_right₀ _ (pos _).ne']
      intro i _ ne
      simp [focus,h,ne]
    · intro x hx y hy
      have h := one_at hy
      have no : ¬ ∃ j, x j = true := of_decide_eq_false (Option.some.inj hx)
      have mem : x h.choose ≠ y h.choose := fun e => no ⟨_,e.trans h.choose_spec⟩
      rw [sum_eq_single_of_mem h.choose (mem_filter.mpr ⟨mem_univ _,mem⟩)]
      · simp only [focus,dite_eq_left h,ite_true,Real.inner_apply]
        exact mul_inv_cancel₀ (sqrt_pos.mpr (piece _)).ne'
      intro i _ ne
      simp [focus,h,ne]
  apply HasWitness.vacuous (sqrt_nonneg _)
  rintro ⟨_,x,hx⟩
  obtain ⟨j,_⟩ := one_at hx
  exact live ⟨j⟩

end PartialComposition.Unbounded.TotalOr
