module

public import MixedRawResponse
public import MixedRawFamilyResponse
public import CertifiedGrowth

@[expose] public section
namespace ThresholdCounting.Mixed.Raw
open Counted Finset ProductPanel ParityScope Certified.Records MixedInput

variable {I : Type} [Fintype I] [DecidableEq I] {d R e : ℕ} {p : I → ℚ} {ε : ℚ}

section Single
variable {K : Type} [Fintype K] [DecidableEq K] {J : K → Type} [∀ i, Fintype (J i)]
    (P : MixedInput I K J d) (io : Order I) (ko : Order K) (js : ∀ i, Order (J i))
    (q : ℕ) (O : MeanOracle R) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (he : 0 < ε)

omit [DecidableEq K] in
theorem canonical_width (growth : Certified.WidthGrowth (P.bound ko) (P.mixedSize p ε q) e) :
    2 ≤ P.mixedSize p ε q ∧ PanelCost.size (P.width ko) ≤ (P.mixedSize p ε q)^e := by
  have le : P.normSize q ≤ P.mixedSize p ε q := by unfold mixedSize; omega
  exact ⟨P.nL_two le,growth.width_power (P.nL_two le) (P.nL_card_K le)⟩

/-- Theorem 6 at the uncached input length. The magnitude promise is on
cleared scores after merging parity masks, not on separate coefficient
encodings. Only construction of the shared sample calls the mean oracle. -/
theorem growing_raw (read : P.ReadBound ko q R) (hr : ε ≤ 1)
    (growth : Certified.WidthGrowth (P.bound ko) (P.mixedSize p ε q) e) :
    let z := run P io ko js q O hp he
    let X := P.mixedSize p ε q + ⌈1/ε⌉₊
    z.cost ≤ X^((e+2)*((mixedExpo O+1400)*2^max d q)) ∧
    ∀ (po : Order (K → Bool)) (event : (K → Bool) → Bool),
      let out := query P io ko js q z.val (truth ko po event)
      |out.val-eventMass (bitLaw p) (event ∘ P.answer)| ≤ ε/2 ∧
      z.cost+out.cost ≤ X^((e+2)*((mixedExpo O+1400+1101)*2^max d q)) := by
  intro z X
  obtain ⟨big,width⟩ := canonical_width P ko q growth
  obtain ⟨_,_,_,pub,ask⟩ := raw_answer P io ko js q O hp he read hr
  refine ⟨pub.trans (Certified.growth_cost big width),fun po event => ?_⟩
  obtain ⟨_,_,acc,fee⟩ := ask po event
  exact ⟨acc,fee.trans (Certified.growth_cost big width)⟩

end Single

variable {F : Type} [Fintype F] [DecidableEq F] [Nonempty F]
    {K : F → Type} [∀ f, Fintype (K f)] [∀ f, DecidableEq (K f)]
    {J : ∀ f, K f → Type} [∀ f k, Fintype (J f k)]
    (P : ∀ f, MixedInput I (K f) (J f) d) (O : MeanOracle R) (io : Order I)
    (ko : ∀ f, Order (K f)) (js : ∀ f k, Order (J f k)) (fo : Order F)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (q : ℕ) (he : 0 < ε)

/-- The input length in each growth promise refers to just that family.
The family count enters outside the scope-dependent power, and the read
bound for this form need only hold within each family. -/
theorem growing_raw_families (read : ∀ f, (P f).ReadBound (ko f) q R) (hr : ε ≤ 1)
    (growth : ∀ f, Certified.WidthGrowth ((P f).bound (ko f)) ((P f).mixedSize p ε q) e) :
    let z := together P O io ko js fo hp q he
    let L := univ.sup fun f => (P f).mixedSize p ε q
    ∀ (f : F) (po : Order (K f → Bool)) (event : (K f → Bool) → Bool),
      let out := queryFamily P io ko js fo q f z.val (truth (ko f) po event)
      |out.val-eventMass (bitLaw p) (event ∘ (P f).answer)| ≤ ε ∧
      z.cost+out.cost ≤ (Fintype.card F+1)^60 *
        (L+⌈1/ε⌉₊)^((e+2)*((famExpo O+9+1101)*2^max d q)) := by
  intro z L f po event out
  have le (j : F) : (P j).mixedSize p ε q ≤ L :=
    le_sup (f:=fun i => (P i).mixedSize p ε q) (mem_univ j)
  have cap (j : F) := canonical_width (P j) (ko j) q (growth j)
  have big := (cap f).1.trans (le f)
  have width : (univ.sup fun i => PanelCost.size ((P i).width (ko i))) ≤ L^e :=
    Finset.sup_le fun i _ => (cap i).2.trans (Nat.pow_le_pow_left (le i) _)
  obtain ⟨_,_,_,_,ask⟩ := raw_family_answer P O io ko js fo hp q he read hr
  obtain ⟨_,_,acc,fee⟩ := ask f po event
  refine ⟨acc,fee.trans (Nat.mul_le_mul_left _ ?_)⟩
  rw [Nat.add_right_comm _ (univ.sup fun i => PanelCost.size ((P i).width (ko i)))]
  exact Certified.growth_cost big width

end ThresholdCounting.Mixed.Raw
