import Tree

namespace IntersectionProtocol.Can
open Finset
variable {X Z : Type*} {D : X → X → Prop} {F : X → X → Z} {c : ℕ}

/-- Attach the selected continuation even when the first tree was called
outside its promise. Depth is bounded in both cases. -/
theorem follow {Y : Type*} (t : Tree X X Y) (b : ℕ) (ht : t.depth ≤ b)
    (next : ∀ z, Can c (fun x y => D x y ∧ t.eval x y = z) F) : Can (c+b) D F := by
  induction t generalizing D b with
  | leaf z => exact (next z).mono (by omega) fun _ _ h => ⟨h, rfl⟩
  | alice f l r il ir =>
    rw [Tree.depth] at ht
    obtain ⟨b, rfl⟩ : ∃ k, b = k+1 := ⟨b-1, by omega⟩
    refine ask false (fun x => f x = true) (ir b (by omega) ?_) (il b (by omega) ?_)
    all_goals
      intro z
      refine (next z).mono le_rfl fun x y h => ⟨h.1.1, ?_⟩
      have he := h.1.2
      simp [side] at he
      simpa [Tree.eval, he] using h.2
  | bob f l r il ir =>
    rw [Tree.depth] at ht
    obtain ⟨b, rfl⟩ : ∃ k, b = k+1 := ⟨b-1, by omega⟩
    refine ask true (fun y => f y = true) (ir b (by omega) ?_) (il b (by omega) ?_)
    all_goals
      intro z
      refine (next z).mono le_rfl fun x y h => ⟨h.1.1, ?_⟩
      have he := h.1.2
      simp [side] at he
      simpa [Tree.eval, he] using h.2

/-- Bob sends at most `n` names. Each round has a continuation flag. -/
theorem report [Nonempty Z] {ι : Type*} [DecidableEq ι] (L n : ℕ) (I : Finset ι)
    (size : I.card ≤ 2^L) (items : X → Finset ι)
    (cap : ∀ x y, D x y → items y ⊆ I ∧ (items y).card ≤ n)
    (next : ∀ S, Can c (fun x y => D x y ∧ items y = S) F) : Can (c+n*(L+1)) D F := by
  induction n generalizing items D with
  | zero =>
    rw [zero_mul, add_zero]
    exact (next ∅).mono le_rfl fun x y h => ⟨h, card_eq_zero.mp (Nat.eq_zero_of_le_zero (cap x y h).2)⟩
  | succ n ih =>
    rw [Nat.succ_mul, ← add_assoc, ← add_assoc]
    refine ask true (fun y => (items y).Nonempty) ?_ ?_
    · refine send true L I (fun i y => i ∈ items y) size ?_ ?_
      · intro x y h
        obtain ⟨i, hi⟩ := h.2
        exact ⟨i, (cap x y h.1).1 hi, hi⟩
      · intro i _
        refine ih (fun y => (items y).erase i) ?_ ?_
        · intro x y h
          obtain ⟨hs, hc⟩ := cap x y h.1.1
          refine ⟨(erase_subset _ _).trans hs, ?_⟩
          rw [card_erase_of_mem (show i ∈ items y from h.2)]
          omega
        · intro U
          refine (next (insert i U)).mono le_rfl fun x y h => ⟨h.1.1.1, ?_⟩
          rw [← h.2, insert_erase (show i ∈ items y from h.1.2)]
    · exact (next ∅).mono (by omega) fun _ _ h => ⟨h.1, not_nonempty_iff_eq_empty.mp h.2⟩
end IntersectionProtocol.Can
