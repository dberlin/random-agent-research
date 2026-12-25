module

public import SlackWidths

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular.Slack
open Joint Widths

abbrev Hi (q n : ℕ) {m : ℕ} (i : Fin m) := Fin (width q (n^n) (i.val+2))

abbrev LowSlot (q n : ℕ) := Fin q ⊕ Fin (width q (n^n) 1)

abbrev RawSlot (q n : ℕ) := LowSlot q n ⊕ Fin q

/-- High tuples meeting a restored strip or an initial low-width strip. -/
abbrev Margin (q n m : ℕ) := {z : ∀ i : Fin m, Hi q n i ⊕ Fin q //
  ∃ i, (∃ j, z i = .inr j) ∨ (∃ j, z i = .inl j ∧ j.val < width q (n^n) 1)}

theorem lowSlot_card (q n : ℕ) : Fintype.card (LowSlot q n) = low q n := by
  rw [← raw_low, raw, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, add_comm]

theorem rawSlot_card (q n : ℕ) : Fintype.card (RawSlot q n) = low q n + q := by
  rw [Fintype.card_sum, lowSlot_card, Fintype.card_fin]

#check Hi
#check LowSlot
#check RawSlot
#check Margin
#check lowSlot_card
#print axioms lowSlot_card
#check rawSlot_card
#print axioms rawSlot_card
end SliceCore.Block.Rectangular.Slack
