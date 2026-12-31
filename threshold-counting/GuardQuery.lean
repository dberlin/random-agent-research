module
public import GcostExact
public import CertifiedEvent

@[expose] public section
noncomputable section
namespace ThresholdCounting.Gcost.Query
open ProductPanel Counted Certified.Records ProjectionGuard

variable {I D K : Type} [Fintype I] [DecidableEq I] [Fintype D] [Fintype K] [DecidableEq K]
    (L E W : I → D → ℚ) (θ : I → ℚ) (β : K → I → ℚ) (τ : K → ℚ)
    (ko : Order K) {m : ℕ} (xs : Fin m → D → Bool)

/-- The bottom test uses the sum of the two supplied rows. Both levels
use exact rational comparisons, including equality. -/
def gates (x : D → Bool) : Counted (K → Bool) := do
  let h ← ccompareRows W θ x
  ccompareRows β τ h

/-- One stored-word read and one scan of the later query. The top
answers form the key, not the possibly much longer list of bottom bits. -/
def row (table : Certified.Records.Query) (j : Fin m) : Counted Bool := do
  tick m
  let y ← gates W θ β τ (xs j)
  let key ← cmapM (fun i => do tick ko.items.length; pure (y i)) ko.items
  scan ko.items.length key table

variable [DecidableEq D]

/-- Form the rational dictionary only once per query. This procedure
uses neither a projection nor an independent-set enumeration. -/
def ask (table : Certified.Records.Query) : Counted ℚ := do
  let w ← csumRows L E
  EmpiricalAnswer.run (row w θ β τ ko xs table)

omit [DecidableEq D] in
lemma gates_value (x : D → Bool) : (gates (L+E) θ β τ x).val = GuardList.answer L E θ β τ x := by
  simp only [gates,bind_val,ccompareRows_val,GuardList.answer]

theorem ask_value (po : Order (K → Bool)) (event : (K → Bool) → Bool) :
    (ask L E θ β τ ko xs (truth ko po event)).val =
      eventFrequency (A:=fun _ : D => Bool) xs (event ∘ GuardList.answer L E θ β τ) := by
  simp only [ask,bind_val,csumRows_val]
  apply EmpiricalAnswer.run_val (A:=fun _ : D => Bool) xs
  intro j
  simp only [row,bind_val,gates_value,cmapM_val,pure_val]
  exact scan_truth ko po event _

variable {μ : D → Bool → ℚ} {ε : ℚ} {T : ℕ}

lemma charges (h : Budget L E θ β τ μ ε T) (x : D → Bool) :
    (csumRows L E).cost + (gates (L+E) θ β τ x).cost ≤ T^80 := by
  have c := canswer_cost h x
  rw [canswer,bind_cost,csumRows_val] at c
  exact c

theorem ask_cost (h : Budget L E θ β τ μ ε T) (table : Certified.Records.Query) :
    (ask L E θ β τ ko xs table).cost ≤ T^80 + EmpiricalAnswer.runB m
      (m + (T^80 + (ko.items.length*(ko.items.length+1) + table.length*(4*ko.items.length+8)))) := by
  simp only [ask,bind_cost,csumRows_val]
  refine Nat.add_le_add ((Nat.le_add_right _ _).trans (charges L E θ β τ h (fun _ => false)))
    (EmpiricalAnswer.run_cost _ ?_)
  intro j
  simp only [row,bind_cost,tick_cost]
  refine Nat.add_le_add le_rfl (Nat.add_le_add
    ((Nat.le_add_left _ _).trans (charges L E θ β τ h (xs j)))
    (Nat.add_le_add (cmapM_cost _ _ ?_) (scan_cost _ _ _)))
  intro i _
  simp

end ThresholdCounting.Gcost.Query
