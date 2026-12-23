import Tree

namespace IntersectionProtocol.Blocks
open Finset

/-- Pick a median of a public finite set of natural thresholds. -/
theorem pivot (V : Finset ℕ) (hn : V.Nonempty) : ∃ s ∈ V,
    (V.filter (· < s)).card ≤ V.card/2 ∧ (V.filter (s < ·)).card ≤ V.card/2 := by
  have h := card_pos.mpr hn
  obtain ⟨I, hi, best⟩ := exists_min_image (V.powersetCard (V.card/2+1))
    (fun I => ∑ i ∈ I, i) (powersetCard_nonempty.mpr (by omega))
  obtain ⟨sub, card⟩ := mem_powersetCard.mp hi
  obtain ⟨s, hs, top⟩ := exists_max_image I id (card_pos.mp (by omega))
  have bot (i) (hv : i ∈ V) (hn : i ∉ I) : s ≤ i := by
    have h : i ∉ I.erase s := fun h => hn (erase_subset _ _ h)
    have h' : insert i (I.erase s) ∈ V.powersetCard (V.card/2+1) := by
      refine mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨hv, (erase_subset _ _).trans sub⟩, ?_⟩
      rw [card_insert_of_notMem h, card_erase_of_mem hs]
      omega
    have b := best _ h'
    rw [sum_insert h, ← sum_erase_add I _ hs] at b
    omega
  refine ⟨s, sub hs, ?_, ?_⟩
  · refine le_trans (b := (I.erase s).card) (card_le_card ?_) (by rw [card_erase_of_mem hs]; omega)
    intro i hi
    obtain ⟨hv, hl⟩ := mem_filter.mp hi
    exact mem_erase.mpr ⟨hl.ne, Classical.byContradiction fun hn => hl.not_ge (bot i hv hn)⟩
  · refine le_trans (b := (V \ I).card) (card_le_card ?_) (by rw [card_sdiff_of_subset sub]; omega)
    intro i hi
    obtain ⟨hv, hl⟩ := mem_filter.mp hi
    exact mem_sdiff.mpr ⟨hv, fun h => hl.not_ge (top i h)⟩

/-- Every continuation carries the domain restriction returned by the
comparison. The target is zero or a member of the public list. -/
theorem search {X Z : Type*} (D : X → X → Prop) (F : X → X → Z) (u : X → X → ℕ)
    (V : Finset ℕ) (L b c : ℕ) (size : V.card < 2^L) (pos : ∀ s ∈ V, 0 < s)
    (range : ∀ x y, D x y → u x y ≤ 0 ∨ u x y ∈ V)
    (ask : ∀ s ∈ V, 0 < s → ∀ E : X → X → Prop, (∀ x y, E x y → D x y) → ∀ r,
      Can r (fun x y => E x y ∧ u x y < s) F →
      Can r (fun x y => E x y ∧ s ≤ u x y) F → Can (r+b) E F)
    (finish : ∀ s, Can c (fun x y => D x y ∧ u x y ≤ s ∧ s ≤ u x y) F) :
    Can (c + L*b) D F := by
  have run (n : ℕ) (W : Finset ℕ) (hs : W.card < 2^n) (hw : W ⊆ V) (l : ℕ)
      (E : X → X → Prop) (sub : ∀ x y, E x y → D x y)
      (ok : ∀ x y, E x y → (u x y ≤ l ∨ u x y ∈ W) ∧ l ≤ u x y) : Can (c+n*b) E F := by
    induction n generalizing W l E with
    | zero =>
      have he : W = ∅ := card_eq_zero.mp (by rw [pow_zero] at hs; omega)
      refine (finish l).mono (by omega) fun x y h => ⟨sub x y h, ?_, (ok x y h).2⟩
      simpa [he] using (ok x y h).1
    | succ n ih =>
      rcases W.eq_empty_or_nonempty with rfl | hne
      · refine (finish l).mono (by omega) fun x y h => ⟨sub x y h, ?_, (ok x y h).2⟩
        simpa using (ok x y h).1
      obtain ⟨s, hS, lo, hi⟩ := pivot W hne
      rw [pow_succ] at hs
      rw [Nat.succ_mul, ← add_assoc]
      refine ask s (hw hS) (pos s (hw hS)) E sub _ ?_ ?_
      · refine ih (W.filter (· < s)) (by omega) ((filter_subset _ _).trans hw) l _
          (fun x y h => sub x y h.1) ?_
        intro x y h
        obtain ⟨hv, hd⟩ := ok x y h.1
        exact ⟨hv.imp_right fun hv => mem_filter.mpr ⟨hv, h.2⟩, hd⟩
      · refine ih (W.filter (s < ·)) (by omega) ((filter_subset _ _).trans hw) (max l s) _
          (fun x y h => sub x y h.1) ?_
        intro x y h
        obtain ⟨hv, hd⟩ := ok x y h.1
        refine ⟨?_, max_le hd h.2⟩
        rcases le_or_gt (u x y) (max l s) with h | h
        · exact .inl h
        · exact .inr (mem_filter.mpr ⟨hv.resolve_left (by omega), by omega⟩)
  exact run L V size subset_rfl 0 D (fun _ _ => id) (fun x y h => ⟨range x y h, Nat.zero_le _⟩)
end IntersectionProtocol.Blocks
