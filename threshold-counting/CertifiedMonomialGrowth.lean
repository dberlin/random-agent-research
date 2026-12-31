module

public import CertifiedGrowth
public import CertifiedMonomialClock

@[expose] public section
namespace ThresholdCounting.Certified.Succinct
open Counted Finset ProductPanel

section Single
variable {I K : Type} [Fintype K] {J : K → Type} {e : ℕ} {ε : ℚ}
    (io : Order I) (ko : Order K) (js : ∀ i, Order (J i))
    (f : ∀ i, J i → Monomial I) (a : K → ℚ) (D U : K → ℕ)

/-- The iterative binary width calculation agrees with the product estimate
at the actual succinct input length, including the two certificate arrays. -/
theorem succinct_width (growth : WidthGrowth U (input io ko js f a D U ε) e) :
    let L := input io ko js f a D U ε
    2 ≤ L ∧ PanelCost.size (widths U) ≤ L^e := by
  intro L
  have raw : monoInputSize io ko js f a ε ≤ L :=
    (Nat.le_succ _).trans (raw_le io ko js f a D U ε)
  have big := (mis_three io ko js f a ε).trans raw
  classical
  have rows := ko.length.ge.trans ((mis_ko io ko js f a ε).trans raw)
  have two : 2 ≤ L := (by decide : 2 ≤ 3).trans big
  rw [show widths U = fun i => extraBits (U i) from funext (widths_eq U)]
  exact ⟨two,growth.width_power two rows⟩

variable [Fintype I] [DecidableEq I] [DecidableEq K] [∀ i, Fintype (J i)] {d : ℕ}
    (c : Cube) (hd : ∀ i j, ((f i j).support c).card ≤ d) (he : 0 < ε)

/-- The fair sign and bit cases of Theorem 1. The output columns are the
original comparisons, not comparisons of the individual reduced terms. -/
theorem growing_monomials (h : Multiples f a D) (hu : Bounded c f a D U)
    (growth : WidthGrowth U (input io ko js f a D U ε) e) :
    let L := input io ko js f a D U ε
    let r := run c io ko js f hd a D U fairLaw he
    (∀ j i, r.val.2 j i = comparisons (Monomial.value c) f a (r.val.1 j) i) ∧
    (∀ event : (K → Bool) → Bool,
      let g := event ∘ comparisons (Monomial.value c) f a
      |eventFrequency r.val.1 g - eventMass fairLaw g| ≤ 3 * ε / 4) ∧
    r.cost ≤ (L + ⌈1/ε⌉₊)^((e+2)*(18620*2^d)) := by
  obtain ⟨big,width⟩ := succinct_width io ko js f a D U growth
  obtain ⟨_,_,cols,acc,cost⟩ := monomials c io ko js f hd a D U he h hu
  exact ⟨cols,fun event => (acc event).2,cost.trans (growth_cost big width)⟩
end Single

section Families
variable {I F : Type} [DecidableEq I] [Fintype I] [Fintype F] [DecidableEq F] [Nonempty F]
    {K : F → Type} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    {J : ∀ i, K i → Type} [∀ i k, Fintype (J i k)] {d e : ℕ} {ε : ℚ}
    (c : Cube) (io : Order I) (ko : ∀ i, Order (K i)) (js : ∀ i k, Order (J i k))
    (fo : Order F) (f : ∀ i k, J i k → Monomial I)
    (hd : ∀ i k j, ((f i k j).support c).card ≤ d)
    (a : ∀ i, K i → ℚ) (D U : ∀ i, K i → ℕ) (he : 0 < ε)

/-- The joint list of Theorem 5. Each family may use its own regime;
only the exponent on its individual input size is required to be common. -/
theorem growing_families (h : ∀ i, Multiples (f i) (a i) (D i))
    (hu : ∀ i, Bounded c (f i) (a i) (D i) (U i))
    (growth : ∀ i, WidthGrowth (U i) (input io (ko i) (js i) (f i) (a i) (D i) (U i) ε) e) :
    let L := maxInput io ko js f a D U ε
    maxProduct U ≤ L^e ∧ (families c io ko js fo f hd a D U he).cost ≤
      (Fintype.card F + 1)^60 * (L + ⌈1/ε⌉₊)^((e+2)*(188210*2^d)) := by
  intro L
  let size := fun i => input io (ko i) (js i) (f i) (a i) (D i) (U i) ε
  have le (i : F) : size i ≤ L := le_sup (f:=size) (mem_univ i)
  have wh (i : F) := succinct_width io (ko i) (js i) (f i) (a i) (D i) (U i) (growth i)
  have width : maxProduct U ≤ L^e := Finset.sup_le fun i _ =>
    (wh i).2.trans (Nat.pow_le_pow_left (le i) e)
  obtain ⟨i⟩ := ‹Nonempty F›
  refine ⟨width,(families_cost c io ko js fo f hd a D U he h hu).trans
    (Nat.mul_le_mul_left _ ?_)⟩
  unfold familySize
  rw [Nat.add_right_comm _ (maxProduct U)]
  exact growth_cost ((wh i).1.trans (le i)) width
end Families

end ThresholdCounting.Certified.Succinct
