module
public import HalfDual

@[expose] public section
namespace PartialComposition.Secret.Linear.ParityPrice
open Finset Unbounded
open scoped Classical
noncomputable section

/-- Vanishing correlation with full parity removes the only monomial of
    degree `card I` from the multilinear interpolation of `q`. -/
theorem drop_top {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {q : Cube I → ℝ}
    (zero : ∑ x, (∏ i, sgn (x i)) * q x = 0) :
    Deg (ordinary I).coord (Fintype.card I - 1) q := by
  let m (z : Cube I) (s : Finset I) (y : Cube I) := ∏ i ∈ s, sgn (z i) * sgn (y i)
  let r (z y : Cube I) := ∑ s ∈ univ.powerset.erase univ, m z s y
  have low (z : Cube I) : Deg (ordinary I).coord (Fintype.card I - 1) (r z) := by
    refine Deg.sum _ (m z) ?_
    intro s hs
    have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨subset_univ s, (mem_erase.mp hs).1⟩)
    rw [card_univ] at lt
    refine Deg.mono ?_ (Nat.le_sub_one_of_lt lt)
    exact Deg.prod s (fun i y => sgn (z i) * (ordinary I).coord i y)
      (fun i _ => (Deg.var i).smul (sgn (z i)))
  let n := (2 : ℝ) ^ Fintype.card I
  have split (z y : Cube I) : r z y =
      (if z = y then n else 0) - (∏ i, sgn (z i)) * ∏ i, sgn (y i) := by
    unfold r m
    rw [sum_erase_eq_sub (mem_powerset.mpr (Subset.refl _)), ← prod_one_add,
      prod_mul_distrib]
    congr 1
    by_cases h : z = y
    · subst z; simp [← sq, sgn_sq, n, one_add_one_eq_two]
    · rw [ite_eq_right h]
      obtain ⟨i, ne⟩ := Function.ne_iff.mp h
      apply prod_eq_zero (mem_univ i)
      cases l : z i <;> cases t : y i <;> simp [l,t] at ne <;> norm_num [sgn]
  have eq : (fun y => (∑ z, q z * r z y) / n) = q := by
    funext y
    simp_rw [split, mul_sub, sum_sub_distrib]
    have cancel : (∑ z, q z * ((∏ i, sgn (z i)) * ∏ i, sgn (y i))) = 0 := by
      simp_rw [← mul_assoc, mul_comm (q _) _, ← sum_mul, zero, zero_mul]
    rw [cancel, sub_zero]
    simp [mul_ite, show n ≠ 0 by unfold n; positivity]
  exact eq ▸ (Deg.sum univ (fun z y => q z * r z y)
    (fun z _ => (low z).smul (q z))).div n

#check drop_top
#print axioms drop_top
end
end PartialComposition.Secret.Linear.ParityPrice
