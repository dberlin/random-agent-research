import FlatMatching

namespace AffineCoverRank.Flats
open Finset Real

/-- One representative in `S` from each occupied coset of `H`. -/
lemma packet_transversal {n : ℕ} (S : Finset (Cube n)) (H : Space n) :
    ∃ T ⊆ S, T.card = (S.image (tr (inc (perp H)))).card ∧
      (∀ x ∈ T, Isolated T H x) ∧ (∀ y ∈ S, ∃ x ∈ T, y+x ∈ H) ∧
      S.card ≤ 2 ^ dim H * T.card := by
  classical
  let q := tr (inc (perp H))
  have same (y x : Cube n) : q y = q x ↔ y+x ∈ H := by
    rw [← add_eq_zero_iff_eq', ← map_add, ← LinearMap.mem_ker,
      show LinearMap.ker q = H from perp_perp H]
  obtain ⟨T, hT, inj, himg⟩ := exists_subset_injOn_image_eq_of_surjOn
    (f := q) S (S.image q) (by rw [coe_image]; exact Set.surjOn_image _ _)
  have cover : ∀ y ∈ S, ∃ x ∈ T, y+x ∈ H := by
    intro y hy
    have h : q y ∈ T.image q := by rw [himg]; exact mem_image_of_mem q hy
    obtain ⟨x, hx, he⟩ := mem_image.mp h
    exact ⟨x, hx, (same y x).mp he.symm⟩
  refine ⟨T, hT, (card_image_iff.mpr inj).symm.trans (congrArg card himg),
    fun x hx y hy h => inj hy hx ((same y x).mpr h), cover, ?_⟩
  have sub : S ⊆ T.biUnion (cell univ H) := by
    intro y hy
    obtain ⟨x, hx, h⟩ := cover y hy
    exact mem_biUnion.mpr ⟨x, hx, mem_cell.mpr ⟨mem_univ _, h⟩⟩
  calc
    S.card ≤ (T.biUnion (cell univ H)).card := card_le_card sub
    _ ≤ ∑ x ∈ T, (cell univ H x).card := card_biUnion_le
    _ = 2 ^ dim H * T.card := by rw [sum_congr rfl (fun x _ => cell_all H x),
      sum_const, smul_eq_mul, mul_comm]

end AffineCoverRank.Flats
