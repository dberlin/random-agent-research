module
public import SingletonMarkov
public import PackingCoordinate

@[expose] public section
namespace PartialComposition.FractionalPacking
open Finset Interpolate
open scoped Classical
noncomputable section

/-- Each copy selects a change from `x` to `z j`. The degree cost of a character
is the sum of the coordinate costs on its support. -/
theorem experiment {I J : Type} [Fintype I] [Fintype J] (x : Cube I) (z : J → Cube I)
    (D : I → ℕ) (d : ℕ) (Q : Cube I → ℝ) (A : Finset (Finset I)) (w : Finset I → ℝ)
    (hp : ∀ y, Q y = ∑ s ∈ A, w s * Interpolate.χ s y) (hb : ∀ y, |Q y| ≤ 1)
    (drop : ∀ j, 2 / 3 ≤ Q x - Q (z j)) (hd : ∀ i, 0 < D i)
    (hc : ∀ i, (((Finset.univ.filter fun j => z j i ≠ x i).card : ℕ) : ℝ) ≤
      4 * (D i : ℝ)^2 / Real.pi^2)
    (hs : ∀ s ∈ A, ∑ i ∈ s, D i ≤ d) : Fintype.card J ≤ 3 * d^2 := by
  let S (i : I) := univ.filter fun j => z j i ≠ x i
  let μ (u : Cube J) (i : I) := coordinate (S i) (D i) (bit i x) u
  have expand (y : I → ℝ) : value Q y = ∑ s ∈ A, w s * ∏ i ∈ s, y i := by
    simp only [value, hp, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro s _
    rw [← char_value, value, mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have vertex (u : Cube J) (y : Cube I) (h : ∀ i, μ u i = bit i y) : value Q (μ u) = Q y := by
    rw [expand, hp]
    simp only [h, χ]
  refine singleton_markov (F := fun u => value Q (μ u)) ?_ ?_ ?_
  · have cost (s : Finset I) : Deg (ordinary J).coord (∑ i ∈ s, D i)
        (fun u => ∏ i ∈ s, μ u i) := by
      induction s using Finset.induction_on with
      | empty => simp only [prod_empty]; exact Deg.constant 1
      | @insert i s hi ih =>
        simp only [sum_insert hi, prod_insert hi]
        exact (coordinate_deg (S i) (D i) (bit i x)).mul ih
    simp only [expand]
    exact Deg.sum A (fun s u => w s * ∏ i ∈ s, μ u i) fun s h =>
      ((cost s).mono (hs s h)).smul (w s)
  · exact fun u => Interpolate.bounded (y := μ u) (fun i =>
      coordinate_bounded (hd i) (hc i) (abs_sgn (x i)).le u) hb
  · intro j
    rw [vertex _ x (fun i => coordinate_none (S i) (D i) (bit i x)), vertex _ (z j)]
    · exact drop j
    · intro i
      rw [show μ (singleFlip j) i = _ from coordinate_singleton (S i) (hd i) (bit i x) j]
      simp only [S, mem_filter, mem_univ, true_and, bit]
      cases z j i <;> cases x i <;> simp [sgn]

#check experiment
#print axioms experiment

end
end PartialComposition.FractionalPacking
