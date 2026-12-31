module
public import MixedRawReads
public import MixedEmpiricalAnswer

@[expose] public section
namespace ThresholdCounting.Mixed.Raw
open Counted MixedInput ProductPanel ParityScope Certified.Records

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
  {J : K → Type} [∀ i, Fintype (J i)] {d : ℕ} (P : MixedInput I K J d)
  (io : Order I) (ko : Order K) (js : ∀ i, Order (J i)) (q : ℕ)
  (xs : List (Bits I))

/-- A query against the stored words. Compute the canonical denominator and
mask bank once, with no range advice, then evaluate the comparisons and scan
an explicit truth table on every occurrence. No call to the mean oracle. -/
def query (table : Query) : Counted ℚ := do
  let z ← prepare P io ko js q
  EmpiricalAnswer.run (P.readEvent ko js xs.get z table)

theorem query_value (po : Order (K → Bool)) (event : (K → Bool) → Bool) :
    (query P io ko js q xs (truth ko po event)).val = eventFrequency xs.get (event ∘ P.answer) := by
  simp only [query,bind_val,prepare_eq]
  apply EmpiricalAnswer.run_val xs.get
  intro j
  simp only [readEvent,bind_val,cansFrom_reference,cans_val,cmapM_val,pure_val]
  exact scan_truth ko po event _

/-- Raw normalization, including the charged reads of the intermediate
bank, plus the tally with indexed row access, key materialization, literal
lookup, and the final rational division. -/
theorem query_cost {X : ℕ} (raw : P.normSize q ≤ X) (table : Query) :
    (query P io ko js q xs table).cost ≤
      (X^256 + X^8) + EmpiricalAnswer.runB xs.length
        (xs.length + (X^30 + (ko.items.length*(ko.items.length+1) + table.length*(4*ko.items.length+8)))) := by
  have big := P.nL_two raw
  have hn := io.unique.length_le_card.trans (P.nL_card_I raw)
  simp only [query,bind_cost,prepare_eq]
  refine Nat.add_le_add (Nat.add_le_add ((P.cprep_cost io ko js raw).trans
    (root_poly big hn le_rfl le_rfl le_rfl).1) (visits_le P ko q raw)) (EmpiricalAnswer.run_cost _ ?_)
  intro j
  simp only [readEvent,bind_cost,tick_cost,cansFrom_reference]
  refine Nat.add_le_add le_rfl (Nat.add_le_add ((P.cans_cost ko js raw _).trans (cansB_le big le_rfl))
    (Nat.add_le_add ?_ (scan_cost _ _ _)))
  apply cmapM_cost
  intro i _
  simp

end ThresholdCounting.Mixed.Raw
