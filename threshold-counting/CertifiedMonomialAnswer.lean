module

public import CertifiedMonomialTape
public import CertifiedMonomialGrowth
public import CertifiedEvent
import all CertifiedResponse

@[expose] public section
namespace ThresholdCounting.Certified.Succinct
open ProductPanel Counted Records EmpiricalAnswer

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    {J : K → Type} [∀ i, Fintype (J i)] {d e : ℕ} {ε : ℚ}
    (c : Cube) (io : Order I) (ko : Order K) (js : ∀ i, Order (J i))
    (f : ∀ i, J i → Monomial I) (hd : ∀ i j, ((f i j).support c).card ≤ d)
    (a : K → ℚ) (D U : K → ℕ) (he : 0 < ε)

/-- One printed tape, independent of the later event. A response reads
only its answer columns and the supplied table. Repetitions are counted. -/
theorem answer_monomials (h : Multiples f a D) (hu : Bounded c f a D U) :
    let X := budget io ko js f a D U ε
    let out := tape c io ko js f hd a D U he
    let xs := (run c io ko js f hd a D U fairLaw he).val.1
    let test := comparisons (Monomial.value c) f a
    0 < out.val.length ∧ (∀ j, 0 < wordMass fairLaw (xs j)) ∧
    out.val = List.ofFn (fun j => row (fun _ => boolRoster) io ko (xs j,test (xs j))) ∧
    out.cost ≤ X^(18620*2^d+2) ∧
    ∀ (po : Order (K → Bool)) (event : (K → Bool) → Bool),
      let r := ask ko.items.length (truth ko po event) out.val
      r.val = eventFrequency xs (event ∘ test) ∧ r.val ∈ Set.Icc (0 : ℚ) 1 ∧
      |r.val - eventMass fairLaw (event ∘ test)| ≤ ε ∧ out.cost + r.cost ≤ X^(18620*2^d+3) := by
  intro X out xs test
  have enc := tape_value c io ko js f hd a D U he h hu
  have fee := tape_cost c io ko js f hd a D U he
  obtain ⟨pos,supp,_,acc,_⟩ := monomials c io ko js f hd a D U he h hu
  have len : out.val.length = CScore.ecount io ko (widths U) he := by
    rw [enc,List.length_ofFn]
  refine ⟨pos.trans_eq len.symm,supp,enc,fee,fun po event => ?_⟩
  intro r
  have value : r.val = eventFrequency xs (event ∘ test) := by
    unfold r
    rw [enc,ask_value]
  rw [value]
  refine ⟨rfl,(acc event).1,(acc event).2.trans (by linarith),?_⟩
  have raw : monoInputSize io ko js f a ε ≤ X := by
    refine (Nat.le_succ _).trans ((raw_le io ko js f a D U ε).trans ?_)
    unfold X budget
    omega
  have big : 2 ≤ X := (by decide : 2 ≤ 3).trans ((mis_three io ko js f a ε).trans raw)
  have hk := (mis_ko io ko js f a ε).trans raw
  have hp : (truth ko po event).length ≤ X := by
    rw [truth,List.length_map,po.length]
    exact (panel_parameters (widths U)).1.trans (Nat.le_add_left _ _)
  have count := (run_cost c io ko js f hd a D U fairLaw he (fun i b => (scalarBits_fair i b).le)).2
  have hm := power_base (y:=X) count rfl
  have price := (ask_cost ko.items.length (truth ko po event) out.val).trans
    (Cache.fraction_price big hk hp (len.le.trans hm))
  exact add_pass big fee price (by have := Nat.one_le_two_pow (n:=d); omega)

/-- Both growth regimes persist even when a full external truth table is
scanned for every printed occurrence, with setup and printing included. -/
theorem answer_growth (h : Multiples f a D) (hu : Bounded c f a D U)
    (growth : WidthGrowth U (input io ko js f a D U ε) e)
    (po : Order (K → Bool)) (event : (K → Bool) → Bool) :
    let out := tape c io ko js f hd a D U he
    let r := ask ko.items.length (truth ko po event) out.val
    out.cost + r.cost ≤ (input io ko js f a D U ε + ⌈1/ε⌉₊)^((e+2)*(18620*2^d+3)) := by
  obtain ⟨big,width⟩ := succinct_width io ko js f a D U growth
  have response := (answer_monomials c io ko js f hd a D U he h hu).2.2.2.2 po event
  exact response.2.2.2.trans (growth_cost big width)

end ThresholdCounting.Certified.Succinct
