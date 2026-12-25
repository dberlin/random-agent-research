module
public import SliceGap
@[expose] public section
namespace PartialComposition.Unbounded
open Finset
open scoped Classical
noncomputable section

variable {I Ω : Type*} [Fintype I] [Fintype Ω] [DecidableEq I]

private theorem slice_pair_moment (μ w : I → Ω → ℝ)
    (hmass : ∀ i, ∑ a, μ i a = 1) (hw : ∀ i, ∑ a, μ i a * w i a = 1) (i j : I) :
    (∑ x : I → Ω, (∏ k, μ k (x k)) * (w i (x i) * w j (x j))) =
      if j = i then ∑ a, μ i a * (w i a)^2 else 1 := by
  let f (k : I) (a : Ω) := μ k a * ((if k = i then w k a else 1) *
    (if k = j then w k a else 1))
  have h : (∑ x : I → Ω, (∏ k, μ k (x k)) * (w i (x i) * w j (x j))) =
      ∏ k, ∑ a, f k a := by
    rw [Fintype.prod_sum (κ := fun _ => Ω) f]
    apply sum_congr rfl
    intro x _
    simp only [f, prod_mul_distrib, prod_ite_eq', mem_univ, ↓reduceIte]
  rw [h]
  split
  · next e =>
      subst j
      rw [prod_eq_single_of_mem i (mem_univ i)]
      · simp [f, sq]
      · intro k _ hk
        simp [f, hk, hmass]
  · next e =>
      apply prod_eq_one
      intro k _
      by_cases hi : k = i
      · subst k
        simp [f, Ne.symm e, hw]
      · by_cases hj : k = j <;> simp [f, hi, hj, hw, hmass, e]

private theorem slice_weighted_cauchy {X : Type*} [Fintype X] (p z : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (ht : ∑ x, p x = 1) :
    (∑ x, p x * |z x|)^2 ≤ ∑ x, p x * (z x)^2 := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun x => Real.sqrt (p x))
    (fun x => Real.sqrt (p x) * |z x|)
  simpa only [← mul_assoc, ← sq, mul_pow, Real.sq_sqrt (hp _), sq_abs, ht, one_mul] using h

/-- The squared first absolute moment is at most the squared mean plus the
sum of the variance bounds. Only coordinates in `S` need second-moment bounds. -/
theorem slice_variance (S : Finset I) (μ v : I → Ω → ℝ) {L : ℝ}
    (hμ : ∀ i a, 0 ≤ μ i a) (hmass : ∀ i, ∑ a, μ i a = 1)
    (hmean : ∀ i, ∑ a, μ i a * v i a = 1)
    (hmom : ∀ i ∈ S, ∑ a, μ i a * (v i a)^2 ≤ L^2) :
    (∑ x : I → Ω, (∏ i, μ i (x i)) * |∑ i ∈ S, v i (x i)|)^2 ≤
      (S.card : ℝ)^2 + (S.card : ℝ) * (L^2 - 1) := by
  let p (x : I → Ω) := ∏ i, μ i (x i)
  let z (x : I → Ω) := ∑ i ∈ S, v i (x i)
  have hp (x) : 0 ≤ p x := prod_nonneg fun i _ => hμ i _
  have ht : ∑ x, p x = 1 := by
    unfold p
    rw [← Fintype.prod_sum (κ := fun _ => Ω) μ]
    simp [hmass]
  refine (slice_weighted_cauchy p z hp ht).trans ?_
  calc
    _ = ∑ i ∈ S, ∑ j ∈ S, ∑ x : I → Ω, p x * (v i (x i) * v j (x j)) := by
      simp only [z, sq, sum_mul]
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, (1 + if j = i then L^2 - 1 else 0) := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j _
      unfold p
      rw [slice_pair_moment μ v hmass hmean]
      split
      · linarith [hmom i hi]
      · simp
    _ = _ := by
      simp [sum_add_distrib, sum_ite_eq', mul_sub, sq]

#check slice_variance
#print axioms slice_variance

end
end PartialComposition.Unbounded
