module
public import MixedCertifiedClock

@[expose] public section
namespace ThresholdCounting.Mixed.MixedInput
open ParityScope ProductPanel
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
  {J : K → Type} [∀ i, Fintype (J i)] {d R : ℕ}

/-- Theorem 6, with the clearing integers and the final-score bounds
    supplied and charged. No width bound on the individual summands and
    no incidence condition on the exempt masks are required. -/
theorem certified_mixed (P : MixedInput I K J d) (io : Order I) (ko : Order K)
    (js : ∀ i, Order (J i)) (D U : K → ℕ) (O : MeanOracle R) {p : I → ℚ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (q : ℕ) {ε : ℚ} (he : 0 < ε) (hr : ε ≤ 1)
    (hd : P.ClearsAt D) (hu : P.RangeAt ko D U) (read : P.ReadAt ko D U q R) :
    let out := P.batchAt io ko js D U O hp q he
    let ys := out.val.2
    0 < out.val.1.val ∧ (∀ j, 0 < wordMass (bitLaw p) (ys j)) ∧
    (∀ e : (K → Bool) → Bool,
      |eventFrequency ys (e ∘ P.answer) - eventMass (bitLaw p) (e ∘ P.answer)| ≤ ε/2) ∧
    out.cost ≤ (P.mixedSize p ε q + Certified.certificateSize D U + ⌈1/ε⌉₊ +
      PanelCost.size (bitsAt U))^((133*(KM+KO*O.expo)+2)*2^(max d q)) := by
  intro out ys
  obtain ⟨n,support,accuracy⟩ := P.batchAt_spec io ko js D U O hp q he hd hu read hr
  exact ⟨n.trans_eq out.val.1.property.symm,support,accuracy,
    (P.batchAt_cost io ko js D U O hp q he read hr).1⟩

end ThresholdCounting.Mixed.MixedInput
