module

public import GaussRationalCost

@[expose] public section

namespace ThresholdCounting.Normal.RationalRun
open Counted ProductPanel

variable {I K : Type} {J : K → Type} {d L : ℕ} {ε : ℚ}
  [Fintype I] [Fintype K] [∀ k, Fintype (J k)]

omit [Fintype I] in
/-- The statistic actually read out of the stored answer bits is their uniform frequency. -/
theorem evaluate_eq (D : Counted (Sample I K)) (event : (K → Bool) → Bool) :
    (evaluate D event).val = eventFrequency (A := fun _ : K => Bool) D.val.answers event :=
  cfrequency_val (A := fun _ : K => Bool) (Fintype.card K) D.val.answers event
    D.val.answers id (fun _ => rfl)

/-- Construction and the combined cost including the final event read. -/
def Budget (L e : ℕ) (ε : ℚ) (D : Counted (Sample I K)) : Prop :=
  D.cost ≤ (L + ⌈1/ε⌉₊) ^ e ∧
  ∀ event, (evaluate D event).cost ≤ (L + ⌈1/ε⌉₊) ^ e

omit [Fintype I] in
private lemma budget_of_evaluate {e : ℕ} {D : Counted (Sample I K)}
    (h : ∀ event, (evaluate D event).cost ≤ (L + ⌈1/ε⌉₊) ^ e) : Budget L e ε D :=
  ⟨(Nat.le_add_right ..).trans (h (fun _ => false)), h⟩

/-- Both regimes refer to the same output. The growth promises are on the integer
coefficients but in terms of the original rational length `L`. -/
def Certified (f : ∀ k, J k → Monomial I) (a m : K → ℚ) (d L : ℕ) (ε : ℚ)
    (D : Counted (Sample I K)) : Prop :=
  Correct f a ε D ∧ Budget L (exponent (2 * Fintype.card K) d) ε D ∧
  ∀ c c', Small (Clear.terms m f) (Clear.thresholds m a) L c →
    Growth (Fintype.card K) L c' → Budget L (exponent (beta c c' d) d) ε D

variable [DecidableEq I] [DecidableEq K] [∀ k, DecidableEq (J k)]
  (io : Order I) (ko : Order K) (js : ∀ k, Order (J k)) (he : 0 < ε) (hr : ε ≤ 1)
  (f : ∀ k, J k → Monomial I) (hd : ∀ k j, (f k j).degree ≤ d) (a : K → ℚ)

include hr

private lemma certified {m : K → ℚ} (hm : Clear.Valid m f a)
    (hl : Clear.size io ko js f a ε ≤ L)
    (hs : Clear.size io ko js (Clear.terms m f) (Clear.thresholds m a) ε ≤ L ^ 10)
    {cost : ℕ} (hc : cost ≤ L ^ 20) :
    Certified f a m d L ε (do
      tick cost
      integer io ko js he (Clear.terms m f) (Clear.degree m hd) (Clear.thresholds m a)) := by
  have hL := (Clear.two io ko js f a ε).trans hl
  have hv : Fintype.card I ≤ L := by
    rw [← io.length]
    exact (gis_io io ko js f a ε).trans hl
  have hk : Fintype.card K ≤ L := by
    rw [← ko.length]
    exact (Clear.rows io ko js f a ε).trans hl
  refine ⟨cleared_correct io ko js he f hd a hr hm cost, budget_of_evaluate ?_, ?_⟩
  · exact integer_cost he _ (Clear.degree m hd) _ io ko js hL hv hk hs hc (Or.inl rfl)
  · intro c c' hS hg
    have hb := widths_le he _ (Clear.degree m hd) _ hL hv hk hm.coeff hm.threshold hS hg
    exact budget_of_evaluate (integer_cost he _ (Clear.degree m hd) _ io ko js hL hv hk hs hc
      (Or.inr hb))

/-- The full encoding may be longer than the scalar and index payload. Use the
same length for the magnitude promise, comparison growth, and running time. -/
theorem supplied_of_length (m : K → ℚ) (hm : Clear.Valid m f a)
    (hl : Clear.inputSize io ko js f a ε m ≤ L) :
    Certified f a m d L ε (supplied io ko js he f hd a m) := by
  rw [supplied_eq]
  exact certified io ko js he hr f hd a hm ((Nat.le_add_right ..).trans hl)
    ((Clear.supplied_size io ko js f a ε m).trans (Nat.pow_le_pow_left hl 10))
    ((Clear.supplied_cost io ko js f a ε m).trans (Nat.pow_le_pow_left hl 20))

theorem automatic_of_length (hl : Clear.size io ko js f a ε ≤ L) :
    Certified f a (Clear.product js f a) d L ε (automatic io ko js he f hd a) := by
  rw [automatic_eq]
  exact certified io ko js he hr f hd a (Clear.product_valid js f a) hl
    ((Clear.automatic_size io ko js f a ε).trans (Nat.pow_le_pow_left hl 10))
    ((Clear.automatic_cost io ko js f a ε).trans (Nat.pow_le_pow_left hl 20))

/-- Supplied positive rational row multipliers. Their bit lengths and all clearing
operations are charged. No smallness hypothesis is needed for fixed `k,d`. -/
theorem supplied_spec (m : K → ℚ) (hm : Clear.Valid m f a) :
    Certified f a m d (Clear.inputSize io ko js f a ε m) ε (supplied io ko js he f hd a m) :=
  supplied_of_length io ko js he hr f hd a m hm le_rfl

/-- Automatic positive clearing, including the threshold denominator. Only the original
input is supplied. The optional growing-comparison bound uses this specific clearing. -/
theorem automatic_spec :
    Certified f a (Clear.product js f a) d (Clear.size io ko js f a ε) ε
      (automatic io ko js he f hd a) :=
  automatic_of_length io ko js he hr f hd a le_rfl

#print axioms evaluate_eq
#print axioms supplied_of_length
#print axioms automatic_of_length

#check supplied_spec
#check automatic_spec
#print axioms supplied_spec
#print axioms automatic_spec

end ThresholdCounting.Normal.RationalRun
