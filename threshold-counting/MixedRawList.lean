module
public import MixedRawReads

@[expose] public section
namespace ThresholdCounting.Mixed.Raw
open ProductPanel MixedInput ParityScope

private theorem close {X m n r c e p t : ℕ} (big : 2 ≤ X) (inv : 1 ≤ p)
    (lo : 2 ≤ t) (hi : t ≤ 266)
    (v : n ≤ X) (a : r ≤ X^8) (len : m ≤ X^t) (cost : c ≤ X^(e*p)) :
    c+r+m*(m+(n+1)^2+1) ≤ X^((e+1400)*p) := by
  have h : 2 ≤ X^t := big.trans (Nat.le_self_pow (by omega) _)
  have fit : n+1 ≤ X^t := by
    have : n+1 ≤ X^2 := by nlinarith
    exact this.trans (Nat.pow_le_pow_right (by omega) lo)
  have price : m*(m+(n+1)^2+1) ≤ (X^t)^5 := by
    have step : m*(m+(n+1)^2+1) ≤ X^t*(X^t+(X^t)^2+1) := by gcongr
    refine step.trans ?_
    generalize X^t = W at h ⊢
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
    ring_nf
    omega
  have fit' : (X^t)^5 ≤ X^(e*p+1330) := by
    rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have only : c+r+m*(m+(n+1)^2+1) ≤ 3*X^(e*p+1330) := by
    have c' := cost.trans (Nat.pow_le_pow_right (by omega : 0 < X) (Nat.le_add_right _ 1330))
    have r' := a.trans (Nat.pow_le_pow_right (by omega : 0 < X) (show 8 ≤ e*p+1330 by omega))
    have z := price.trans fit'
    omega
  refine only.trans ((Nat.mul_le_mul_right _ (show 3 ≤ X^2 by nlinarith)).trans ?_)
  rw [← pow_add,Nat.add_mul]
  exact Nat.pow_le_pow_right (by omega) (by omega)

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
  {J : K → Type} [∀ i, Fintype (J i)] {d R : ℕ} (P : MixedInput I K J d)
  (io : Order I) (ko : Order K) (js : ∀ i, Order (J i)) (q : ℕ)
  (O : MeanOracle R) {p : I → ℚ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) {ε : ℚ} (he : 0 < ε)

/-- Theorem 6 for rational input alone. The program computes all clearing
    factors, ranges, merged masks and exemptions, and emits the selected
    words in order. R is used only at the terminal rotation estimator. -/
theorem raw_list (read : P.ReadBound ko q R) (hr : ε ≤ 1) :
    let z := run P io ko js q O hp he
    (∃ xs : Fin (P.len io ko he) → Bits I, z.val = List.ofFn xs ∧
      0 < P.len io ko he ∧ (∀ j, 0 < wordMass (bitLaw p) (xs j)) ∧
      ∀ e : (K → Bool) → Bool,
        |eventFrequency xs (e ∘ P.answer) - eventMass (bitLaw p) (e ∘ P.answer)| ≤ ε/2) ∧
    z.cost ≤ (P.mixedSize p ε q + ⌈1/ε⌉₊ + PanelCost.size (P.width ko)) ^
      ((mixedExpo O + 1400)*2^max d q) := by
  rw [run_eq]
  refine ⟨⟨P.mixedList O io ko hp q he,rfl,P.mixed_counting O io ko hp q read he hr⟩,?_⟩
  have bound : P.normSize q ≤ P.mixedSize p ε q + ⌈1/ε⌉₊ + PanelCost.size (P.width ko) := by
    unfold mixedSize; omega
  exact close (e:=mixedExpo O) (t:=266) (P.nL_two bound) Nat.one_le_two_pow (by decide) le_rfl
    (io.unique.length_le_card.trans (P.nL_card_I bound)) (visits_le P ko q bound)
    (P.len_le ko io js p q he) (P.cmixed_cost ko O io js hp q read he hr)

end ThresholdCounting.Mixed.Raw
