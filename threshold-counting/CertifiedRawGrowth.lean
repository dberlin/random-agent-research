module

public import CertifiedRawFamilies

@[expose] public section
namespace ThresholdCounting.Certified.Raw
open Finset ProductPanel Records

variable {I : Type} {A : I → Type} [DecidableEq I] [∀ i, Fintype (A i)]
    {d e : ℕ} {ε : ℚ} (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (io : Order I)

section Tables
variable {K : Type} [Fintype K] {J : K → Type} [∀ i, Fintype (J i)]
    (ko : Order K) (js : ∀ k, Order (J k)) (f : ∀ k, J k → RationalTable A d) (a : K → ℚ)
    (he : 0 < ε)

/-- Growth in the original input length, before writing any computed
multipliers. Both comparison-count hypotheses use this same length. -/
theorem width_power (growth : WidthGrowth (U f a) (tableInputSize w letters io ko js f a ε) e) :
    PanelCost.size (widths f a) ≤ (tableInputSize w letters io ko js f a ε)^e := by
  have size := growth.width_power (tis_two w letters io ko js f a ε) (by
    classical
    exact ko.length.ge.trans (tis_ko w letters io ko js f a ε))
  unfold U D at size
  rw [exact_range] at size
  exact size

variable [Fintype I] [∀ i, DecidableEq (A i)] [DecidableEq K]

theorem growing_tables (hw : ∀ i b, 0 ≤ w i b) (total : ∀ i, ∑ b, w i b = 1)
    (growth : WidthGrowth (U f a) (tableInputSize w letters io ko js f a ε) e) :
    let X := tableInputSize w letters io ko js f a ε + ⌈1/ε⌉₊
    let out := solve w letters io ko js f a he
    out.cost ≤ X^((e+2)*(12*(2*(18620*2^d)+2)+1)) ∧
    ∀ (po : Order (K → Bool)) (event : (K → Bool) → Bool),
      let accept := event ∘ comparisons RationalTable.value f a
      let r := ask ko.items.length (truth ko po event) out.val
      r.val ∈ Set.Icc (0 : ℚ) 1 ∧ |r.val - eventMass w accept| ≤ ε ∧
      out.cost + r.cost ≤ X^((e+2)*(12*(2*(18620*2^d)+3)+1)) := by
  intro X out
  have width := width_power w letters io ko js f a growth
  have big := tis_two w letters io ko js f a ε
  obtain ⟨_,_,_,build,reply⟩ := answer w letters io ko js f a he hw total
  refine ⟨build.trans (growth_cost big width),?_⟩
  intro po event accept r
  obtain ⟨_,b,err,cost⟩ := reply po event
  exact ⟨b,err,cost.trans (growth_cost big width)⟩

end Tables

variable {F : Type} [Fintype F] [Nonempty F] {K : F → Type} [∀ i, Fintype (K i)]
    {J : ∀ i, K i → Type} [∀ i k, Fintype (J i k)]
    (ko : ∀ i, Order (K i)) (js : ∀ i k, Order (J i k)) (fo : Order F)
    (f : ∀ i k, J i k → RationalTable A d) (a : ∀ i, K i → ℚ) (he : 0 < ε)
    [Fintype I] [∀ i, DecidableEq (A i)] [DecidableEq F] [∀ i, DecidableEq (K i)]

/-- Different families may obey different regimes, each assessed at its
own unaugmented length. The common exponent and maximal length suffice
for the construction and any one subsequently selected query. -/
theorem growing_families (hw : ∀ i b, 0 ≤ w i b) (total : ∀ i, ∑ b, w i b = 1)
    (growth : ∀ i, WidthGrowth (bankU f a i)
      (tableInputSize w letters io (ko i) (js i) (f i) (a i) ε) e) :
    let H := Fintype.card F
    let X := largest w letters io ko js f a ε + ⌈1/ε⌉₊
    let out := solveFamilies w letters io ko js fo f a he
    out.cost ≤ (H+1)^60 * X^((e+2)*(12*(374410*2^d+2)+1)) ∧
    ∀ (i : F) (po : Order (K i → Bool)) (event : (K i → Bool) → Bool),
      let accept := event ∘ Families.answers f a i
      let r := askFamily letters io ko js fo f a i (truth (ko i) po event) out.val
      r.val ∈ Set.Icc (0 : ℚ) 1 ∧ |r.val - eventMass w accept| ≤ ε ∧
      out.cost + r.cost ≤ (H+1)^60 * X^((e+2)*(12*(374410*2^d+3)+1)) := by
  intro H X out
  obtain ⟨i⟩ := ‹Nonempty F›
  have big := (tis_two w letters io (ko i) (js i) (f i) (a i) ε).trans (le_largest w letters io ko js f a ε i)
  have bound : width f a ≤ (largest w letters io ko js f a ε)^e := by
    refine Finset.sup_le fun j _ => ?_
    exact (width_power w letters io (ko j) (js j) (f j) (a j) (growth j)).trans
      (Nat.pow_le_pow_left (le_largest w letters io ko js f a ε j) e)
  have pay (p : ℕ) : (largest w letters io ko js f a ε + width f a + ⌈1/ε⌉₊)^p ≤ X^((e+2)*p) := by
    rw [Nat.add_right_comm _ (width f a)]
    exact growth_cost big bound
  obtain ⟨_,_,_,_,build,reply⟩ := answer_families w letters io ko js fo f a he hw total
  refine ⟨build.trans (Nat.mul_le_mul_left _ (pay _)),?_⟩
  intro j po event accept r
  obtain ⟨_,b,err,cost⟩ := reply j po event
  exact ⟨b,err,cost.trans (Nat.mul_le_mul_left _ (pay _))⟩

end ThresholdCounting.Certified.Raw
