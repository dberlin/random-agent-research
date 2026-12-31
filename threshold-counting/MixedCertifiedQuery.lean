module
public import MixedEmpiricalAnswer
import all MixedRawQueryCost

@[expose] public section
namespace ThresholdCounting.Mixed.MixedInput
open Counted ProductPanel ParityScope Certified.Records

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
  {J : K → Type} [∀ i, Fintype (J i)] {d : ℕ} (P : MixedInput I K J d)
  (io : Order I) (ko : Order K) (js : ∀ i, Order (J i)) (D U : K → ℕ) (q : ℕ)

/-- Charge normalization, sign tests, truth-table lookup and rational
averaging on a supplied sample. This price does not require a read
promise or a rotation estimator. The meter includes access to the
selected family's records if the sample is shared. -/
theorem frequencyAt_price {X H m : ℕ} (xs : Fin m → Bits I) (hd : P.ClearsAt D)
    (hu : P.RangeAt ko D U) (hm : 0 < m) (po : Order (K → Bool)) (event : (K → Bool) → Bool)
    (hs : P.sourceSize D U q ≤ X) (hw : PanelCost.size (bitsAt U) ≤ X)
    (len : m ≤ (H+1)*X^266) :
    10*H + (P.frequencyAt io ko js D U q xs (truth ko po event)).cost ≤ (H+1)^60 * X^1100 := by
  have paid := P.paidAt D U (le_refl (P.sourceSize D U q))
  have big := (P.nL_two paid.raw).trans hs
  have hn := io.unique.length_le_card.trans ((P.nL_card_I paid.raw).trans hs)
  have hk := ko.unique.length_le_card.trans ((P.nL_card_K paid.raw).trans hs)
  have labels := po.length.trans_le ((panel_parameters (bitsAt U)).1.trans hw)
  have setup := (root_poly big hn hs le_rfl le_rfl).1
  have score := cansB_le big hs
  have h := Raw.query_arithmetic big hk labels len setup (Nat.zero_le _) score
  rw [Nat.add_zero] at h
  exact (Nat.add_le_add_left (P.frequencyAt_spec io ko js D U q xs hd hu hm po event).2.2 _).trans h

end ThresholdCounting.Mixed.MixedInput
