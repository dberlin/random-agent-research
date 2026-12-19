module
public import TailModel
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
noncomputable section
namespace CutTail
open Finset
variable {V : Type} [DecidableEq V] [Fintype V]

private theorem fixed_eq (w : V → V → ℕ) (c : V → ℝ) (S : Finset V) :
    fixed w c S = (∑ i ∈ S, (c i + ∑ j, (w i j : ℝ))) -
      ∑ e ∈ S ×ˢ S, (w e.1 e.2 : ℝ) := by
  simp only [fixed, sum_sdiff_eq_sub (subset_univ S), sum_sub_distrib,
    sum_add_distrib, sum_product, add_sub_assoc]

theorem fixed_submod (w : V → V → ℕ) (c : V → ℝ) : Submod (fixed w c) := by
  intro S T
  simp only [fixed_eq, sub_add_sub_comm]
  rw [sum_union_inter]
  apply sub_le_sub le_rfl
  rw [← sum_union_inter, product_inter_product]
  apply add_le_add_left
  apply sum_le_sum_of_subset_of_nonneg
  · exact union_subset (product_subset_product subset_union_left subset_union_left)
      (product_subset_product subset_union_right subset_union_right)
  · intro e _ _
    exact Nat.cast_nonneg _

private theorem marginal_fixed (w : V → V → ℕ) (c : V → ℝ) (i : V)
    (S : Finset V) (hi : i ∉ S) :
    marginal (fixed w c) i S = c i + (∑ j, (w i j : ℝ)) - w i i -
      ((∑ j ∈ S, (w i j + w j i)) : ℕ) := by
  simp only [marginal, fixed_eq, sum_product, sum_insert hi, Nat.cast_sum,
    Nat.cast_add, sum_add_distrib]
  ring

theorem dictionary (w : V → V → ℕ) (c : V → ℝ) (b : ℕ) (i : V) :
    ∃ D : Finset ℝ, D.card ≤ 2^(heavy w b i).card * (2 * Fintype.card V * 2^b + 1) ∧
      ∀ S, i ∉ S → marginal (fixed w c) i S ∈ D := by
  classical
  let H := heavy w b i
  let d := fun j => w i j + w j i
  let limit := 2 * Fintype.card V * 2^b
  let value := fun p : Finset V × ℕ =>
    c i + (∑ j, (w i j : ℝ)) - w i i - ((∑ j ∈ p.1, d j) + p.2 : ℕ)
  refine ⟨(H.powerset ×ˢ range (limit + 1)).image value, ?_, ?_⟩
  · apply card_image_le.trans
    rw [card_product, card_powerset, card_range]
  intro S hi
  have hlight : ∑ j ∈ S \ H, d j ≤ limit := by
    calc
      _ ≤ (S \ H).card • (2^b + 2^b : ℕ) := by
        apply sum_le_card_nsmul
        intro j hj
        have h := (mem_sdiff.mp hj).2
        simp only [H, heavy, mem_filter, mem_univ, true_and, not_or, not_le] at h
        exact Nat.add_le_add h.1.le h.2.le
      _ = (S \ H).card * (2^b + 2^b) := smul_eq_mul _ _
      _ ≤ Fintype.card V * (2^b + 2^b) := Nat.mul_le_mul_right _ (card_le_univ _)
      _ = limit := by unfold limit; ring
  refine mem_image.mpr ⟨(S ∩ H, ∑ j ∈ S \ H, d j),
    mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_range.mpr (Nat.lt_succ_of_le hlight)⟩, ?_⟩
  simp only [value, sum_inter_add_sum_sdiff, marginal_fixed w c i S hi, d]

end CutTail
