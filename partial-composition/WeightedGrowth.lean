module

public import WeightedCompare
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted
open Finset

/-- The gauge per unit of cutoff decreases, including past the end of the vector. -/
theorem gauge_ratio {N r s : ℕ} {v : Fin N → ℝ} (pos : ∀ i, 0 ≤ v i)
    (order : Antitone v) (hr : 0 < r) (rs : r ≤ s) :
    (r : ℝ) * gauge v s ≤ (s : ℝ) * gauge v r := by
  let P (k : ℕ) := univ.filter (fun i : Fin N => i.val < k)
  let Q (k : ℕ) := univ.filter (fun i : Fin N => k ≤ i.val)
  let S := (P s).filter (fun i => ¬ i.val < r)
  let A := ∑ i ∈ P r, v i
  have ha : 0 ≤ A := sum_nonneg fun i _ => pos i
  have rp : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have le : (r : ℝ) ≤ s := Nat.cast_le.mpr rs
  have card : S.card ≤ s - r := by
    refine le_trans ?_ (card_range (s - r)).le
    refine card_le_card_of_injOn (fun i => i.val - r) ?_ ?_
    · intro i hi
      have ⟨hi', hlo⟩ := mem_filter.mp hi
      have hhi := (mem_filter.mp hi').2
      exact mem_range.mpr (by change i.val - r < s - r; omega)
    · intro i hi j hj eq
      have := (mem_filter.mp hi).2
      have := (mem_filter.mp hj).2
      apply Fin.ext; dsimp at eq; omega
  -- A new index witnesses that the entire old prefix exists.
  have point (i : Fin N) (hi : i ∈ S) : (r : ℝ) * v i ≤ A := by
    have lo : r ≤ i.val := Nat.le_of_not_lt (mem_filter.mp hi).2
    have full : r ≤ (P r).card := by
      let f : Fin r → Fin N := fun j => ⟨j.val, by omega⟩
      simpa using (card_le_card_of_injOn (s := univ) (t := P r) f
        (fun j _ => mem_filter.mpr ⟨mem_univ _, j.isLt⟩)
        (fun _ _ _ _ eq => Fin.ext (congrArg (fun k : Fin N => k.val) eq)))
    calc
      _ ≤ ((P r).card : ℝ) * v i := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr full) (pos i)
      _ = ∑ _j ∈ P r, v i := by rw [sum_const, nsmul_eq_mul]
      _ ≤ A := sum_le_sum fun j hj => order (show j ≤ i from
        Nat.le_trans (Nat.le_of_lt (mem_filter.mp hj).2) lo)
  have head : (r : ℝ) * ∑ i ∈ P s, v i ≤ (s : ℝ) * A := by
    have split : (P s).filter (fun i => i.val < r) = P r := by
      ext i; simp only [P, mem_filter, mem_univ, true_and]; omega
    rw [← sum_filter_add_sum_filter_not (P s) (fun i => i.val < r), split, mul_add]
    calc
      _ ≤ (r : ℝ) * A + ∑ _i ∈ S, A := by
        refine add_le_add le_rfl ?_
        rw [mul_sum]; exact sum_le_sum point
      _ ≤ (r : ℝ) * A + ↑(s - r) * A := by
        rw [sum_const, nsmul_eq_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card) ha)
      _ = _ := by rw [Nat.cast_sub rs]; ring
  let T (k : ℕ) := ∑ i ∈ Q k, v i ^ 2
  have sub : Q s ⊆ Q r := fun i hi =>
    mem_filter.mpr ⟨mem_univ i, rs.trans (mem_filter.mp hi).2⟩
  have shrink : T s ≤ T r := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)
  have nonneg (k : ℕ) : 0 ≤ T k := sum_nonneg fun _ _ => sq_nonneg _
  have tail : (r : ℝ) * √((s : ℝ) * T s) ≤ (s : ℝ) * √((r : ℝ) * T r) := by
    calc
      _ = √((r : ℝ) ^ 2 * (s * T s)) := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq rp.le]
      _ ≤ √((s : ℝ) ^ 2 * (r * T r)) := by
        apply Real.sqrt_le_sqrt
        calc
          _ = (r : ℝ) * s * (r * T s) := by ring
          _ ≤ (r : ℝ) * s * (s * T r) := mul_le_mul_of_nonneg_left
            (mul_le_mul le shrink (nonneg s) (Nat.cast_nonneg s)) (by positivity)
          _ = _ := by ring
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg s)]
  unfold gauge
  rw [mul_add, mul_add]
  exact add_le_add head tail

#check gauge_ratio
#print axioms gauge_ratio
end PartialComposition.Weighted
