module
public import GuardPinRows

@[expose] public section
noncomputable section
namespace ThresholdCounting.Gcost.CertifiedRows.Dictionary
open Counted Finset Guard7 ProjectionGuard ProjectionGuard.GuardPanel ProjectionGuard.Sparse2
open scoped Classical

abbrev Rows (I J : Type) := List (Finset I × Finset J)

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
  (L E : I → J → ℚ) (rows : Rows I J) {d : ℕ}

/-- The first matching record supplies the mask; an omitted entry means
an empty mask. Only these effective masks are promised to work. Repeated
keys, irrelevant entries, the empty key and empty masks are all allowed. -/
structure ValidPins (d : ℕ) : Prop where
  small : ∀ t : IndependentSet (realRows L), (joinMask t.val rows).val.card ≤ d*t.val.card
  off : ∀ t : IndependentSet (realRows L), ∀ (j : I) (α : I → ℝ), j ∉ t.val →
    realRows L j = ∑ i ∈ t.val, α i • realRows L i →
      ∃ s : Finset J, s.card ≤ d ∧ ∀ k ∉ (joinMask t.val rows).val, k ∉ s →
        realRows E j k - ∑ i ∈ t.val, α i * realRows E i k = 0

def masks (h : ValidPins L E rows d) : SparseDiff (realRows L) (realRows E) d where
  pin t := (joinMask t.val rows).val
  pin_card := h.small
  sparse := h.off

theorem literal (p : PinRows L E d) : ValidPins L E p.rows d :=
  ⟨p.decode.pin_card,p.decode.sparse⟩

/-- One framing bit per record, one terminator, and two fixed-width bit
vectors per record. Unused and duplicate entries count at full length. -/
def bits := 1 + rows.length*(Fintype.card I + Fintype.card J + 1)

/-- The two rosters queried by one estimate after positive row scaling.
Their `Finset I` keys are unchanged by the pullback in `transport`. -/
def visits (M : I → ℕ) :=
  (∑ z : Term (realRows (scale L M)), (joinMask z.1.val rows).cost) +
  (∑ t : IndependentSet (realRows (scale L M)), (joinMask t.val rows).cost)

theorem visits_le (M : I → ℕ) (pos : ∀ i, 0 < M i) :
    visits L rows M ≤ joinCharge (termsA L) (Fintype.card I) (Fintype.card J) rows.length := by
  rw [← terms L M pos,joinCharge,← card_terms]
  exact roster_cost
    (fun z : Term (realRows (scale L M)) => (joinMask z.1.val rows).cost)
    (fun t : IndependentSet (realRows (scale L M)) => (joinMask t.val rows).cost)
    (rows.length*maskVisit (Fintype.card I) (Fintype.card J))
    (fun z => join_cost z.1.val rows) (fun t => join_cost t.val rows)
    (independent_count (scale L M))

omit [DecidableEq I] in
theorem length_le : rows.length ≤ bits rows :=
  (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_add_left _ _)

end ThresholdCounting.Gcost.CertifiedRows.Dictionary
end
