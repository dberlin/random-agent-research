import FlatLoss

namespace AffineCoverRank.Flats
open Finset
noncomputable section
variable {n : ℕ}

theorem first_sparse (Y E : Finset (Cube n)) (V : Space n) (α : ℝ)
    (sat : ∀ x ∈ E, ∀ y, x+y ∈ V → y ∈ E)
    (old : ((Y ∩ E).card : ℝ) ≤ α * E.card) :
    ∃ F : Finset (Cube n), E ⊆ F ∧ (∀ x ∈ F, ∀ y, x+y ∈ V → y ∈ F) ∧
      ((Y ∩ F).card : ℝ) ≤ α * F.card ∧
      ∀ x, x ∉ F → α * (2:ℝ)^dim V ≤ (cell Y V x).card := by
  classical
  let D := univ.filter fun x => x ∉ E ∧ ((cell Y V x).card : ℝ) < α * 2^dim V
  have memD (x) : x ∈ D ↔ x ∉ E ∧ ((cell Y V x).card : ℝ) < α * 2^dim V := by
    simp only [D, mem_filter, mem_univ, true_and]
  have closed (x) (hx : x ∈ D) (y) (h : x+y ∈ V) : y ∈ D := by
    obtain ⟨hne, hs⟩ := (memD x).mp hx
    rw [cell_eq Y h] at hs
    exact (memD y).mpr ⟨fun hy => hne (sat y hy x (by rwa [add_comm])), hs⟩
  refine ⟨E ∪ D, subset_union_left, ?_, ?_, ?_⟩
  · intro x hx y h
    exact mem_union.mpr ((mem_union.mp hx).imp (fun he => sat x he y h)
      (fun hd => closed x hd y h))
  · have disj : Disjoint E D := disjoint_left.mpr fun x he hd => ((memD x).mp hd).1 he
    rw [inter_union_distrib_left, card_union_of_disjoint (disj.mono inter_subset_right
      inter_subset_right), card_union_of_disjoint disj, Nat.cast_add, Nat.cast_add, mul_add]
    refine add_le_add old ?_
    apply le_of_mul_le_mul_right _ (show 0 < (2:ℝ)^dim V by positivity)
    calc
      _ = ∑ y ∈ Y ∩ D, ∑ x ∈ D, if y+x ∈ V then (1:ℝ) else 0 := by
        rw [← nsmul_eq_mul, ← sum_const]
        refine sum_congr rfl fun y hy => ?_
        have e : D.filter (fun x => y+x ∈ V) = cell univ V y := by
          ext x
          rw [mem_filter, mem_cell, add_comm x y]
          exact ⟨fun h => ⟨mem_univ _, h.2⟩,
            fun h => ⟨closed y (mem_inter.mp hy).2 x h.2, h.2⟩⟩
        rw [← sum_filter, e, sum_const, nsmul_eq_mul, mul_one, cell_all]
        norm_num
      _ ≤ ∑ _x ∈ D, α * (2:ℝ)^dim V := by
        rw [sum_comm]
        refine sum_le_sum fun x hx => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) ((memD x).mp hx).2.le
        intro y hy
        obtain ⟨hY, h⟩ := mem_filter.mp hy
        exact mem_cell.mpr ⟨(mem_inter.mp hY).1, h⟩
      _ = _ := by rw [sum_const, nsmul_eq_mul, ← mul_assoc, mul_comm _ α]
  · intro x hx
    exact le_of_not_gt fun h => hx (mem_union.mpr (Or.inr ((memD x).mpr
      ⟨fun he => hx (mem_union_left _ he), h⟩)))

end
end AffineCoverRank.Flats
