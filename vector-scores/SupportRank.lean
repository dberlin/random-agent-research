module

public import Mathlib

@[expose] public section

namespace VectorScores

open scoped Classical

variable {X Y K : Type*} [Field K] [Fintype Y] {D : ℕ}

/-- Every nonzero column meets the support of some row in a row basis. -/
theorem nonzero_columns_le [Fintype X] (M : Matrix X Y K)
    (hs : ∀ x, (Finset.univ.filter fun y => M x y ≠ 0).card ≤ D) :
    (Finset.univ.filter fun y => ∃ x, M x y ≠ 0).card ≤ D * M.rank := by
  obtain ⟨ι, a, ha, hspan, hlin⟩ := exists_linearIndependent' K M.row
  let := Fintype.ofInjective a ha
  let S := fun i => Finset.univ.filter fun y => M (a i) y ≠ 0
  have cover : (Finset.univ.filter fun y => ∃ x, M x y ≠ 0) ⊆ Finset.univ.biUnion S := by
    intro y hy
    obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hy).2
    by_contra hout
    have hmem : M.row x ∈ Submodule.span K (Set.range (M.row ∘ a)) := by
      rw [hspan]
      exact Submodule.subset_span (Set.mem_range_self x)
    apply hx
    refine Submodule.span_induction (p := fun v _ => v y = 0) ?_ rfl ?_ ?_ hmem
    · rintro _ ⟨i, rfl⟩
      by_contra hn
      exact hout (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩⟩)
    · intro u v _ _ hu hv
      simp [hu, hv]
    · intro b v _ hv
      simp [hv]
  calc
    _ ≤ (Finset.univ.biUnion S).card := Finset.card_le_card cover
    _ ≤ ∑ i, (S i).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : ι, D := Finset.sum_le_sum fun i _ => hs (a i)
    _ = D * M.rank := by
      rw [M.rank_eq_finrank_span_row, ← hspan, finrank_span_eq_card hlin]
      simp [Nat.mul_comm]

/-- On any restriction retaining at least `r` rows, fewer than `c` columns
can vanish. No minimum size is needed for the selected column set. -/
theorem dense_rectangle_rank (M : Matrix X Y K) {r c : ℕ}
    (hs : ∀ x, (Finset.univ.filter fun y => M x y ≠ 0).card ≤ D)
    (hd : ∀ (A : Finset X) (B : Finset Y), r ≤ A.card → c ≤ B.card →
      ∃ x ∈ A, ∃ y ∈ B, M x y ≠ 0)
    (R : Finset X) (C : Finset Y) (hr : r ≤ R.card) :
    C.card < c + D * (Matrix.of fun (x : ↥R) (y : ↥C) => M x y).rank := by
  let N := Matrix.of fun (x : ↥R) (y : ↥C) => M x y
  have hs' (x : ↥R) : (Finset.univ.filter fun y => N x y ≠ 0).card ≤ D := by
    refine le_trans (Finset.card_le_card_of_injOn Subtype.val ?_
      Subtype.val_injective.injOn) (hs x)
    intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩
  let P := fun y : ↥C => ∃ x, N x y ≠ 0
  let Z := Finset.univ.filter fun y => ¬ P y
  have hz : Z.card < c := by
    by_contra! h
    obtain ⟨x, hx, _, hy, hxy⟩ := hd R (Z.map (Function.Embedding.subtype _)) hr
      (by rwa [Finset.card_map])
    obtain ⟨y, hyZ, rfl⟩ := Finset.mem_map.mp hy
    exact (Finset.mem_filter.mp hyZ).2 ⟨⟨x, hx⟩, hxy⟩
  have split : (Finset.univ.filter P).card + Z.card = C.card := by
    rw [show Z = Finset.univ.filter (fun y => ¬ P y) from rfl,
      Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_coe]
  rw [← split, Nat.add_comm]
  exact Nat.add_lt_add_of_lt_of_le hz (nonzero_columns_le N hs')

end VectorScores
