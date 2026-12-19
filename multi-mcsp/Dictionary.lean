module

public import Model

@[expose] public section
namespace Multi
noncomputable section
open Finset
open scoped Classical

variable {V D : Type} [Fintype V] [Fintype D]

namespace Blocks

def block (q : D → ℕ) (j : ℕ) : Finset D := univ.filter fun x => q x = j

def through (q : D → ℕ) (s : Finset D) (j : ℕ) : Finset D := s.filter fun x => q x ≤ j

/-- All block subsets and all row prefixes, before discarding free or unused sets. -/
def pool (S : V → Finset D) (q : D → ℕ) (r : ℕ) : Finset (Finset D) :=
  (range r).biUnion fun j =>
    (block q j).powerset ∪ univ.image fun v => through q (S v) j

def family (S : V → Finset D) (q : D → ℕ) (r : ℕ) : Finset (Finset D) :=
  (pool S q r).filter fun a => 2 ≤ a.card ∧ ∃ v, a ⊆ S v

variable {S : V → Finset D} {q : D → ℕ} {r : ℕ} {a : Finset D}

private theorem mem_pool : a ∈ pool S q r ↔
    ∃ j < r, a ⊆ block q j ∨ ∃ v, through q (S v) j = a := by
  simp only [pool, mem_biUnion, mem_range, mem_union, mem_powerset, mem_image, mem_univ,
    true_and]

/-- A block subset can lose one coordinate. For a prefix, skip empty final blocks
and split off the last occupied block unless the entire set is already local. -/
private theorem split_pool (ha : a ∈ pool S q r) (hs : 2 ≤ a.card) :
    ∃ b c : Finset D, b ∪ c = a ∧ b.card < a.card ∧ c.card < a.card ∧
      b ∈ pool S q r ∧ c ∈ pool S q r := by
  by_cases hloc : ∃ j < r, a ⊆ block q j
  · obtain ⟨j, hj, hsub⟩ := hloc
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < a.card by omega)
    exact ⟨{x}, a.erase x, by rw [singleton_union, insert_erase hx],
      by rw [card_singleton]; omega, card_erase_lt_of_mem hx,
      mem_pool.mpr ⟨j, hj, .inl (singleton_subset_iff.mpr (hsub hx))⟩,
      mem_pool.mpr ⟨j, hj, .inl ((erase_subset _ _).trans hsub)⟩⟩
  obtain ⟨j, hj, hsub | ⟨v, hv⟩⟩ := mem_pool.mp ha
  · exact (hloc ⟨j, hj, hsub⟩).elim
  induction j with
  | zero =>
    exfalso
    refine hloc ⟨0, hj, ?_⟩
    rw [← hv]
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, Nat.eq_zero_of_le_zero (mem_filter.mp hx).2⟩
  | succ j ih =>
    have hj' : j < r := by omega
    by_cases he : through q (S v) j = a
    · exact ih hj' he
    let c := (S v).filter fun x => q x = j + 1
    have hc : c ⊆ block q (j + 1) := fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
    have hu : through q (S v) j ∪ c = a := by
      rw [← hv]
      ext x
      by_cases hx : x ∈ S v
      · simp only [through, c, mem_union, mem_filter, hx, true_and]
        omega
      · simp [through, c, hx]
    have hb : through q (S v) j ⊆ a := hu ▸ subset_union_left
    have hc' : c ⊆ a := hu ▸ subset_union_right
    exact ⟨_, c, hu, card_lt_card ⟨hb, fun h' => he (Subset.antisymm hb h')⟩,
      card_lt_card ⟨hc', fun h' => hloc ⟨j + 1, hj, h'.trans hc⟩⟩,
      mem_pool.mpr ⟨j, hj', .inr ⟨v, rfl⟩⟩, mem_pool.mpr ⟨j + 1, hj, .inl hc⟩⟩

theorem family_dictionary (S : V → Finset D) (hq : ∀ x, q x < r) :
    Dictionary S (family S q r) where
  small _ ha := (mem_filter.mp ha).2.1
  localize _ ha := (mem_filter.mp ha).2.2
  complete v := by
    by_cases h : (S v).card ≤ 1
    · exact .inl h
    obtain ⟨x, _⟩ := card_pos.mp (show 0 < (S v).card by omega)
    refine .inr (mem_filter.mpr ⟨mem_pool.mpr ⟨r - 1, ?_, .inr ⟨v, ?_⟩⟩, by omega,
      v, Subset.rfl⟩)
    · have := hq x
      omega
    · exact filter_true_of_mem fun y _ => Nat.le_sub_one_of_lt (hq y)
  split a ha := by
    obtain ⟨hp, hs, v, hv⟩ := mem_filter.mp ha
    obtain ⟨b, c, hu, hb, hc, hbp, hcp⟩ := split_pool hp hs
    have keep (s : Finset D) (hm : s ∈ pool S q r) (hsub : s ⊆ a) :
        s.card ≤ 1 ∨ s ∈ family S q r := by
      by_cases h : s.card ≤ 1
      · exact .inl h
      exact .inr (mem_filter.mpr ⟨hm, by omega, v, hsub.trans hv⟩)
    exact ⟨b, c, hu, hb, hc, keep b hbp (hu ▸ subset_union_left),
      keep c hcp (hu ▸ subset_union_right)⟩

theorem family_card (S : V → Finset D) (q : D → ℕ) (r : ℕ) (hn : 2 ≤ Fintype.card V)
    (hw : ∀ j, (block q j).card ≤ Nat.log 2 (Fintype.card V)) :
    (family S q r).card ≤ r * (Fintype.card V + Fintype.card V) := by
  apply (card_filter_le _ _).trans
  unfold pool
  refine (card_biUnion_le_card_mul _ _ (Fintype.card V + Fintype.card V) ?_).trans ?_
  · intro j _
    apply (card_union_le _ _).trans
    apply Nat.add_le_add
    · rw [card_powerset]
      exact (Nat.pow_le_pow_right (by decide : 0 < 2) (hw j)).trans
        (Nat.pow_log_le_self 2 (by omega))
    · exact card_image_le.trans (le_of_eq card_univ)
  · rw [card_range]

theorem block_card (idx : D → ℕ) (hinj : Function.Injective idx) {w : ℕ} (hw : 0 < w)
    (j : ℕ) : (block (fun x => idx x / w) j).card ≤ w := by
  suffices (block (fun x => idx x / w) j).card ≤ (range w).card by simpa using this
  apply card_le_card_of_injOn (fun x => idx x % w)
  · exact fun x _ => mem_range.mpr (Nat.mod_lt _ hw)
  intro x hx y hy hxy
  apply hinj
  have hx' : idx x / w = j := (mem_filter.mp hx).2
  have hy' : idx y / w = j := (mem_filter.mp hy).2
  exact (Nat.mod_add_div (idx x) w).symm.trans
    ((congrArg₂ (· + ·) hxy (congrArg (w * ·) (hx'.trans hy'.symm))).trans
      (Nat.mod_add_div (idx y) w))

end Blocks

/-- Use the supplied coordinate numbering and blocks of width `⌊log₂ n⌋`. -/
def dictionaryOf (S : V → Finset D) (K : ℕ) (idx : D → ℕ) : Finset (Finset D) :=
  Blocks.family S (fun x => idx x / Nat.log 2 (Fintype.card V)) (2 * K)

theorem dictionaryOf_spec (S : V → Finset D) (K : ℕ) (idx : D → ℕ)
    (hn : 2 ≤ Fintype.card V) (hinj : Function.Injective idx)
    (hidx : ∀ x, idx x < K * (Nat.log 2 (Fintype.card V) + 1)) :
    Dictionary S (dictionaryOf S K idx) ∧
      (dictionaryOf S K idx).card ≤ 4 * K * Fintype.card V := by
  have hw := Nat.log_pos (by decide : 1 < 2) hn
  constructor
  · apply Blocks.family_dictionary
    intro x
    apply (Nat.div_lt_iff_lt_mul hw).mpr
    apply (hidx x).trans_le
    rw [mul_comm 2 K, mul_assoc]
    exact Nat.mul_le_mul_left K (by omega)
  · apply (Blocks.family_card S _ _ hn (Blocks.block_card idx hinj hw)).trans
    exact le_of_eq (by ring)

/-- The dictionary for any finite coordinate type, numbered by `Fintype.equivFin`. -/
def dictionary (S : V → Finset D) (K : ℕ) : Finset (Finset D) :=
  dictionaryOf S K fun x => (Fintype.equivFin D x).val

theorem dictionary_spec (S : V → Finset D) (K : ℕ) (hn : 2 ≤ Fintype.card V)
    (hd : Fintype.card D ≤ K * (Nat.log 2 (Fintype.card V) + 1)) :
    Dictionary S (dictionary S K) ∧ (dictionary S K).card ≤ 4 * K * Fintype.card V := by
  exact dictionaryOf_spec S K (fun x => (Fintype.equivFin D x).val) hn
    (fun _ _ h => (Fintype.equivFin D).injective (Fin.ext h))
    (fun x => (Fintype.equivFin D x).isLt.trans_le hd)

end
end Multi
