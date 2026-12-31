module
public import MixedCertifiedResponse
public import MixedCertifiedReplies
public import CertifiedGrowth

@[expose] public section
namespace ThresholdCounting.Mixed
open Counted Finset ProductPanel ParityScope Certified.Records MixedInput

variable {I : Type} [Fintype I] [DecidableEq I] {d R e : ℕ} {p : I → ℚ} {ε : ℚ}

namespace MixedInput
variable {K : Type} [Fintype K] [DecidableEq K] {J : K → Type} [∀ i, Fintype (J i)]
  (P : MixedInput I K J d) (io : Order I) (ko : Order K) (js : ∀ i, Order (J i))
  (D U : K → ℕ) (O : MeanOracle R) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (q : ℕ) (he : 0 < ε)

omit [DecidableEq K] in
theorem certificate_width (growth : Certified.WidthGrowth U (P.sizeAt D U p ε q) e) :
    2 ≤ P.sizeAt D U p ε q ∧ PanelCost.size (bitsAt U) ≤ (P.sizeAt D U p ε q)^e := by
  have raw : P.normSize q ≤ P.sizeAt D U p ε q := by unfold sizeAt mixedSize; omega
  exact ⟨P.nL_two raw,growth.width_power (P.nL_two raw) (P.nL_card_K raw)⟩

/-- The growing-comparison assertion of Theorem 6 on the charged
encoding, including an arbitrary later Boolean query. The two cases of
`WidthGrowth` refer to the final cleared integer scores. -/
theorem growing_mixed (hd : P.ClearsAt D) (hu : P.RangeAt ko D U)
    (read : P.ReadAt ko D U q R) (hr : ε ≤ 1)
    (growth : Certified.WidthGrowth U (P.sizeAt D U p ε q) e) :
    let z := P.publishAt io ko js D U O hp q he
    let L := P.sizeAt D U p ε q
    ∀ (po : Order (K → Bool)) (event : (K → Bool) → Bool),
      let out := P.frequencyAt io ko js D U q z.val.get (truth ko po event)
      |out.val-eventMass (bitLaw p) (event ∘ P.answer)| ≤ ε/2 ∧
      z.cost+out.cost ≤ (L+⌈1/ε⌉₊)^((e+2)*((133*(KM+KO*O.expo)+2+1400+1101)*2^max d q)) := by
  intro z L po event out
  obtain ⟨big,width⟩ := P.certificate_width D U q growth
  obtain ⟨_,_,_,_,reply⟩ := P.certified_answer io ko js D U O hp q he hd hu read hr
  obtain ⟨_,_,acc,fee⟩ := reply po event
  exact ⟨acc,fee.trans (Certified.growth_cost big width)⟩

end MixedInput

namespace CertifiedFamilies
variable {F : Type} [Fintype F] [DecidableEq F] [Nonempty F]
  {K : F → Type} [∀ f, Fintype (K f)] [∀ f, DecidableEq (K f)]
  {J : ∀ f, K f → Type} [∀ f k, Fintype (J f k)]
  (P : ∀ f, MixedInput I (K f) (J f) d) (O : MeanOracle R) (io : Order I)
  (ko : ∀ f, Order (K f)) (js : ∀ f k, Order (J f k)) (D U : ∀ f, K f → ℕ)
  (fo : Order F) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (q : ℕ) (he : 0 < ε)

/-- Different families may use different score-growth regimes at a
common power bound. Family count is not folded into `L` or `2^max d q`. -/
theorem growing_replies (valid : ValidAt P ko D U q R) (hr : ε ≤ 1)
    (growth : ∀ f, Certified.WidthGrowth (U f) ((P f).sizeAt (D f) (U f) p ε q) e) :
    let z := run P O io ko js D U fo hp q he
    let L := univ.sup fun f => (P f).sizeAt (D f) (U f) p ε q
    ∀ (f : F) (po : Order (K f → Bool)) (event : (K f → Bool) → Bool),
      let out := reply P io ko js D U fo q f z.val (truth (ko f) po event)
      |out.val-eventMass (bitLaw p) (event ∘ (P f).answer)| ≤ ε ∧
      z.cost+out.cost ≤ (Fintype.card F+1)^60 *
        (L+⌈1/ε⌉₊)^((e+2)*((famExpo O+20+1101)*2^max d q)) := by
  intro z L f po event out
  have le (j : F) : (P j).sizeAt (D j) (U j) p ε q ≤ L :=
    le_sup (f:=fun i => (P i).sizeAt (D i) (U i) p ε q) (mem_univ j)
  have bound (j : F) := (P j).certificate_width (D j) (U j) q (growth j)
  have big := (bound f).1.trans (le f)
  have width : (univ.sup fun i => PanelCost.size (bitsAt (U i))) ≤ L^e :=
    Finset.sup_le fun i _ => (bound i).2.trans (Nat.pow_le_pow_left (le i) _)
  obtain ⟨_,_,_,_,answer⟩ := certified_replies P O io ko js D U fo hp q he valid hr
  obtain ⟨_,_,acc,fee⟩ := answer f po event
  refine ⟨acc,fee.trans (Nat.mul_le_mul_left _ ?_)⟩
  rw [Nat.add_right_comm _ (univ.sup fun i => PanelCost.size (bitsAt (U i)))]
  exact Certified.growth_cost big width

end CertifiedFamilies
end ThresholdCounting.Mixed
