module
public import WeightedReal

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted
open Finset

/-- Positive prices leave only finitely many coefficient vectors below a fixed budget. -/
theorem grid_min {n : ℕ} {μ : Fin n → ℝ} (pos : ∀ i, 0 < μ i) (S : Set ℝ)
    (ne : S.Nonempty) (tight : ∀ B ∈ S, ∃ a : Fin n → ℕ,
      (∑ i, (a i : ℝ) * μ i) ∈ S ∧ (∑ i, (a i : ℝ) * μ i) ≤ B) : ∃ D, IsLeast S D := by
  obtain ⟨B, hB⟩ := ne
  let cost (a : Fin n → ℕ) := ∑ i, (a i : ℝ) * μ i
  let cap (i : Fin n) := ⌊B / μ i⌋₊
  let value (a : ∀ i, Fin (cap i + 1)) := cost (fun i => a i)
  let grid := Set.range value ∩ S
  have fin : grid.Finite := (Set.finite_range value).inter_of_left S
  have below (C : ℝ) (hC : C ∈ S) (h : C ≤ B) : ∃ D ∈ grid, D ≤ C := by
    obtain ⟨a, ha, hac⟩ := tight C hC
    have bound (i) : a i ≤ cap i := by
      apply Nat.le_floor
      apply (le_div_iff₀ (pos i)).mpr
      exact (single_le_sum (f := fun j => (a j : ℝ) * μ j)
        (fun j _ => mul_nonneg (Nat.cast_nonneg _) (pos j).le) (mem_univ i)).trans (hac.trans h)
    exact ⟨cost a, ⟨⟨fun i => ⟨a i, Nat.lt_succ_of_le (bound i)⟩, rfl⟩, ha⟩, hac⟩
  obtain ⟨E, hE, hEB⟩ := below B hB le_rfl
  have hne : fin.toFinset.Nonempty := ⟨E, fin.mem_toFinset.mpr hE⟩
  let D := fin.toFinset.min' hne
  have hD : D ∈ grid := fin.mem_toFinset.mp (min'_mem _ hne)
  have least {x} (hx : x ∈ grid) : D ≤ x := min'_le _ x (fin.mem_toFinset.mpr hx)
  refine ⟨D, hD.2, ?_⟩
  intro C hC
  rcases le_total C B with h | h
  · obtain ⟨F, hF, hFC⟩ := below C hC h
    exact (least hF).trans hFC
  · exact (least hE).trans (hEB.trans h)

#check grid_min
#print axioms grid_min
end PartialComposition.Weighted
