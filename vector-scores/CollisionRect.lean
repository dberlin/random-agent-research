module

public import VectorRank

@[expose] public section

namespace VectorScores.Circuit

open Finset

variable {X Y J I D : Type*} [Fintype X] [Fintype Y] [Fintype J] [Fintype I] [Fintype D]
    (N : Circuit X Y J I D)

/-- A distinguished mode lets us index a cover by only `q²` ordered pairs:
the diagonal slots represent comparisons with the distinguished mode.
Each pair needs at most `q` rectangles, one per row difference. -/
theorem collision_rectangle (hJ : Fintype.card J = 3 ^ Fintype.card D + 1) :
    ∃ (j l : J) (A : Finset X) (B : Finset Y), j ≠ l ∧
      Fintype.card X * Fintype.card Y ≤ (3 ^ Fintype.card D) ^ 3 * A.card * B.card ∧
      ∀ x ∈ A, ∀ y ∈ B, N.score j x y = N.score l x y := by
  classical
  let V := D → ZMod 3
  let q := 3 ^ Fintype.card D
  have hv : Fintype.card V = q := by rw [Fintype.card_fun, ZMod.card]
  obtain ⟨z⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card J by omega)
  let S := (univ : Finset J).erase z
  have hs : S.card = q := by rw [card_erase_of_mem (mem_univ z), card_univ, hJ]; rfl
  have hpos : 0 < q := by unfold q; positivity
  obtain ⟨w, hw⟩ := card_pos.mp (hs.symm ▸ hpos : 0 < S.card)
  let T := (S ×ˢ S) ×ˢ (univ : Finset V)
  let other := fun i k : J => if i = k then z else k
  choose a b hab using N.score_difference
  let A := fun t : (J × J) × V => univ.filter fun x => a t.1.1 (other t.1.1 t.1.2) x = t.2
  let B := fun t : (J × J) × V => univ.filter fun y => t.2 + b t.1.1 (other t.1.1 t.1.2) y = 0
  let R := fun t => A t ×ˢ B t
  have cover : (univ : Finset (X × Y)) ⊆ T.biUnion R := by
    rintro ⟨x, y⟩ _
    obtain ⟨i, k, hik, he⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun j => N.score j x y)
      (show Fintype.card V < Fintype.card J by rw [hv, hJ]; exact Nat.lt_succ_self _)
    have pair : ∃ u ∈ S, ∃ v ∈ S, N.score u x y = N.score (other u v) x y := by
      by_cases hi : i = z
      · subst i
        have hk : k ∈ S := mem_erase.mpr ⟨hik.symm, mem_univ _⟩
        exact ⟨k, hk, k, hk, by simpa [other] using he.symm⟩
      have hi' : i ∈ S := mem_erase.mpr ⟨hi, mem_univ _⟩
      by_cases hk : k = z
      · subst k
        exact ⟨i, hi', i, hi', by simpa [other] using he⟩
      exact ⟨i, hi', k, mem_erase.mpr ⟨hk, mem_univ _⟩, by simpa [other, hik] using he⟩
    obtain ⟨u, hu, v, hv', huv⟩ := pair
    refine mem_biUnion.mpr ⟨((u, v), a u (other u v) x),
      mem_product.mpr ⟨mem_product.mpr ⟨hu, hv'⟩, mem_univ _⟩,
      mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, rfl⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩⟩
    exact (hab u (other u v) x y).symm.trans (sub_eq_zero.mpr huv)
  obtain ⟨t, ht, hmax⟩ := T.exists_max_image (fun t => (R t).card)
    ⟨((w, w), 0), mem_product.mpr ⟨mem_product.mpr ⟨hw, hw⟩, mem_univ _⟩⟩
  refine ⟨t.1.1, other t.1.1 t.1.2, A t, B t, ?_, ?_, ?_⟩
  · have hi := (mem_erase.mp (mem_product.mp (mem_product.mp ht).1).1).1
    unfold other
    split <;> assumption
  · calc
      _ = (univ : Finset (X × Y)).card := by rw [card_univ, Fintype.card_prod]
      _ ≤ ∑ s ∈ T, (R s).card := (card_le_card cover).trans card_biUnion_le
      _ ≤ ∑ _s ∈ T, (R t).card := sum_le_sum hmax
      _ = _ := by
        rw [sum_const, smul_eq_mul, show T.card = q ^ 3 by
          unfold T; rw [card_product, card_product, hs, card_univ, hv]; ring]
        rw [show (R t).card = (A t).card * (B t).card from card_product _ _, ← mul_assoc]
  · intro x hx y hy
    apply sub_eq_zero.mp
    rw [hab, (mem_filter.mp hx).2]
    exact (mem_filter.mp hy).2

/-- On the large collision rectangle, nonconstancy only at the reached
columns suffices for the binary rank bound. -/
theorem collision_rectangle_rank (hJ : Fintype.card J = 3 ^ Fintype.card D + 1)
    (table : (D → ZMod 3) → ZMod 2 → ZMod 2) :
    ∃ (j l : J) (A : Finset X) (B : Finset Y), j ≠ l ∧
      Fintype.card X * Fintype.card Y ≤ (3 ^ Fintype.card D) ^ 3 * A.card * B.card ∧
      (∀ x ∈ A, ∀ y ∈ B, N.score j x y = N.score l x y) ∧
      ((∀ x : A, ∀ y : B, table (N.score j x y) 0 ≠ table (N.score j x y) 1) →
        (Matrix.of fun (x : A) (y : B) => N.output table j x y - N.output table l x y).rank ≤
          2 * N.odd.card + 1) := by
  obtain ⟨j, l, A, B, hne, hsize, he⟩ := N.collision_rectangle hJ
  exact ⟨j, l, A, B, hne, hsize, he, N.output_difference_rank table j l
    (fun x : A => x.val) (fun y : B => y.val) (fun x y => he x x.property y y.property)⟩

end VectorScores.Circuit
