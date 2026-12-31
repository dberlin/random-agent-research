module

public import MonoPacketAnswer
public import CertifiedMonomialClock
public import MonoFamilies

@[expose] public section
namespace ThresholdCounting.MonoFamilies.PacketRead
open Counted ProductPanel Certified Families Finset

variable {I F : Type} [DecidableEq I] [Fintype I] [Fintype F] [DecidableEq F] [Nonempty F]
  {K : F → Type} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  {J : ∀ i, K i → Type} [∀ i k, Fintype (J i k)] {d : ℕ} {ε : ℚ}
  (c : Cube) (io : Order I) (ko : ∀ i, Order (K i)) (js : ∀ i k, Order (J i k)) (fo : Order F)
  (f : ∀ i k, J i k → Monomial I) (hd : ∀ i k j, ((f i k j).support c).card ≤ d)
  (a : ∀ i, K i → ℚ) (D U : ∀ i, K i → ℕ) (he : 0 < ε)

/-- The supplied-width family list, read from the actual published words.
No enlargement to the canonical widths or use of expanded local tables. -/
theorem supplied (h : ∀ i, Succinct.Multiples (f i) (a i) (D i))
    (hu : ∀ i, Succinct.Bounded c (f i) (a i) (D i) (U i)) :
    let z := Succinct.families c io ko js fo f hd a D U he
    let Y := Succinct.familySize io ko js f a D U ε
    z.cost ≤ (Fintype.card F+1)^60 * Y^(188210*2^d) ∧ Serves c io ko js fo f hd a ε Y z.val := by
  intro z Y
  obtain ⟨pos,_,eq,support,acc,cost⟩ := Succinct.certified_families c io ko js fo f hd a D U he h hu
  refine ⟨cost,serve c io ko js fo f hd a ε he ?_ ?_ (by unfold Y Succinct.familySize; omega)
    z.val _ pos eq support acc⟩
  · intro i
    have size : Succinct.input io (ko i) (js i) (f i) (a i) (D i) (U i) ε ≤
        Succinct.maxInput io ko js f a D U ε :=
      le_sup (f:=fun j => Succinct.input io (ko j) (js j) (f j) (a j) (D j) (U j) ε) (mem_univ i)
    unfold Succinct.input at size
    unfold Y Succinct.familySize
    omega
  · have pat : patterns K ≤ Succinct.maxProduct U := by
      refine Finset.sup_le fun i _ => ?_
      have b := (panel_parameters (Succinct.widths (U i))).1
      rw [Fintype.card_fun,Fintype.card_bool] at b
      exact b.trans (le_sup (f:=fun j => PanelCost.size (Succinct.widths (U j))) (mem_univ i))
    unfold Y Succinct.familySize
    omega

/-- Binary-power, uncertified presentation. The family computation includes
normalization; subsequent answers are for the original, unnormalized powers. -/
theorem canonical [∀ i k, DecidableEq (J i k)] (hr : ε ≤ 1) :
    let z := MonoFamilies.run c io ko js fo f a hd he
    let Y := MonoFamilies.maxInput io ko js f a ε + maxWidth c f hd a + ⌈1/ε⌉₊
    z.cost ≤ (Fintype.card F+1)^60 * Y^(210001*2^d) ∧ Serves c io ko js fo f hd a ε Y z.val := by
  intro z Y
  obtain ⟨pos,_,eq,support,acc,cost⟩ := families_bit_cost c io ko js fo f a hd he hr
  refine ⟨cost,serve c io ko js fo f hd a ε he ?_ ?_ (by unfold Y; omega) z.val _ pos eq support acc⟩
  · intro i
    have size : monoInputSize io (ko i) (js i) (f i) (a i) ε +
        BinaryPowers.inputSize (ko i) (js i) (f i) ≤ MonoFamilies.maxInput io ko js f a ε :=
      le_sup (f:=fun j => monoInputSize io (ko j) (js j) (f j) (a j) ε +
        BinaryPowers.inputSize (ko j) (js j) (f j)) (mem_univ i)
    unfold Y
    omega
  · have pat : patterns K ≤ maxWidth c f hd a := by
      refine Finset.sup_le fun i _ => ?_
      have b := (panel_parameters (mwidths c (f i) (hd i) (a i))).1
      rw [Fintype.card_fun,Fintype.card_bool] at b
      exact b.trans (le_sup (f:=fun j => PanelCost.size (mwidths c (f j) (hd j) (a j))) (mem_univ i))
    unfold Y
    omega

end ThresholdCounting.MonoFamilies.PacketRead
