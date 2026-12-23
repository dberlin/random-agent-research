import FlatMatching

namespace AffineCoverRank.Flats
open Finset
noncomputable section
variable {n : ℕ}

/-- Charge the dense V-cells through a D-cell, counting each target at most
once per point of a translate of the intersection. -/
theorem dense_fiber_charge (Y F : Finset (Cube n)) (V D : Space n) (z : Cube n) (α : ℝ)
    (dense : ∀ x, x ∉ F → α * (2:ℝ)^dim V ≤ (cell Y V x).card) :
    α * (2:ℝ)^(dim V - dim (V ⊓ D)) * (cell (Y \ F) D z).card ≤
      (cell Y (V ⊔ D) z).card := by
  classical
  let A := cell (Y \ F) D z
  let B := cell Y (V ⊔ D) z
  have row (x) (hx : x ∈ A) : B.filter (fun y => y+x ∈ V) = cell Y V x := by
    ext y
    rw [mem_filter, mem_cell, mem_cell]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1,
      plus_mem ((le_sup_left : V ≤ V ⊔ D) h.2)
        ((le_sup_right : D ≤ V ⊔ D) (mem_cell.mp hx).2)⟩, h.2⟩⟩
  have column (y : Cube n) : (A.filter fun x => y+x ∈ V).card ≤ 2^dim (V ⊓ D) := by
    rcases (A.filter fun x => y+x ∈ V).eq_empty_or_nonempty with he | ⟨a, ha⟩
    · rw [he, card_empty]; exact Nat.zero_le _
    obtain ⟨ha, hya⟩ := mem_filter.mp ha
    rw [← cell_all (V ⊓ D) a]
    apply card_le_card
    intro x hx
    obtain ⟨hx, hyx⟩ := mem_filter.mp hx
    exact mem_cell.mpr ⟨mem_univ _, plus_mem (by rwa [add_comm]) hya,
      plus_mem (mem_cell.mp hx).2 (by rw [add_comm]; exact (mem_cell.mp ha).2)⟩
  have hd : dim (V ⊓ D) ≤ dim V := Submodule.finrank_mono inf_le_left
  apply le_of_mul_le_mul_right _ (show 0 < (2:ℝ)^dim (V ⊓ D) by positivity)
  rw [mul_right_comm, mul_assoc α, ← pow_add, Nat.sub_add_cancel hd]
  calc
    _ = ∑ _x ∈ A, α * (2:ℝ)^dim V := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ x ∈ A, ∑ y ∈ B, if y+x ∈ V then (1:ℝ) else 0 := by
      refine sum_le_sum fun x hx => ?_
      rw [sum_boole, row x hx]
      exact dense x (mem_sdiff.mp (mem_cell.mp hx).1).2
    _ ≤ ∑ _y ∈ B, (2:ℝ)^dim (V ⊓ D) := by
      rw [sum_comm]
      refine sum_le_sum fun y _ => ?_
      rw [sum_boole]
      exact_mod_cast column y
    _ = _ := by rw [sum_const, nsmul_eq_mul]

end
end AffineCoverRank.Flats
