module
public import MixedCertifiedQuery
public import MixedRawQueryCost
public import FamilyStored
import all MixedRawList

@[expose] public section
namespace ThresholdCounting.Mixed.MixedInput
open Counted ProductPanel ParityScope Certified.Records

private theorem emit_cost {X m n c e p t : ℕ} (big : 2 ≤ X) (inv : 1 ≤ p)
    (low : 2 ≤ t) (high : t ≤ 266) (v : n ≤ X) (len : m ≤ X^t) (fee : c ≤ X^(e*p)) :
    c+m*(m+(n+1)^2+1) ≤ X^((e+1400)*p) := by
  have paid := Raw.close big inv low high v (Nat.zero_le _) len fee
  rwa [Nat.add_zero] at paid

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
  {J : K → Type} [∀ i, Fintype (J i)] {d R : ℕ} (P : MixedInput I K J d)
  (io : Order I) (ko : Order K) (js : ∀ i, Order (J i)) (D U : K → ℕ)
  (O : MeanOracle R) {p : I → ℚ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (q : ℕ)
  {ε : ℚ} (he : 0 < ε)

/-- Copy the computed words into a list, including traversals for each
row and every bit of that row. The bound certificate is read by `batchAt`. -/
def publishAt : Counted (List (Bits I)) := do
  let batch ← P.batchAt io ko js D U O hp q he
  Raw.emit batch.2 io.items.length

/-- Theorem 6 in the supplied-bound model. Both the set of nonexempt
masks and the width product refer to the actual certificate `U`, not to
an automatic range bound for the individual summands. -/
theorem certified_answer (hd : P.ClearsAt D) (hu : P.RangeAt ko D U)
    (read : P.ReadAt ko D U q R) (hr : ε ≤ 1) :
    let z := P.publishAt io ko js D U O hp q he
    let X := P.baseAt D U p ε q
    let e := 133*(KM+KO*O.expo)+2+1400
    0 < z.val.length ∧ z.val.length = termsAt io ko U he ∧
    (∀ x ∈ z.val, 0 < wordMass (bitLaw p) x) ∧ z.cost ≤ X^(e * 2^max d q) ∧
    ∀ (po : Order (K → Bool)) (event : (K → Bool) → Bool),
      let a := P.frequencyAt io ko js D U q z.val.get (truth ko po event)
      let accept := event ∘ P.answer
      a.val = eventFrequency z.val.get accept ∧ a.val ∈ Set.Icc (0:ℚ) 1 ∧
      |a.val - eventMass (bitLaw p) accept| ≤ ε/2 ∧
      z.cost + a.cost ≤ X^((e+1101)*2^max d q) := by
  intro z X e
  let y := P.batchAt io ko js D U O hp q he
  have tape : z.val = List.ofFn y.val.2 := rfl
  have len : z.val.length = termsAt io ko U he := by rw [tape,List.length_ofFn]
  obtain ⟨pos,supp,acc⟩ := P.batchAt_spec io ko js D U O hp q he hd hu read hr
  obtain ⟨fee,num⟩ := P.batchAt_cost io ko js D U O hp q he read hr
  have live := pos.trans_eq len.symm
  have src : P.sourceSize D U q ≤ X := by unfold X baseAt sizeAt sourceSize mixedSize; omega
  have raw : P.normSize q ≤ X := (Nat.le_add_right _ _).trans src
  have big := P.nL_two raw
  have printed : z.cost ≤ X^(e*2^max d q) := by
    have charge := emit_cost (X:=P.baseAt D U p ε q) (n:=io.items.length)
      (m:=termsAt io ko U he) (c:=(P.batchAt io ko js D U O hp q he).cost)
      (e:=133*(KM+KO*O.expo)+2) (p:=2^max d q) (t:=266)
      big Nat.one_le_two_pow (by decide) le_rfl
      (io.unique.length_le_card.trans (P.nL_card_I raw)) num fee
    exact charge
  refine ⟨live,len,?_,printed,fun po event => ?_⟩
  · intro x hx
    rw [tape] at hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    exact supp j
  intro a accept
  obtain ⟨val,unit,_⟩ := P.frequencyAt_spec io ko js D U q z.val.get hd hu live po event
  refine ⟨val,unit,?_,?_⟩
  · have hv : a.val = eventFrequency z.val.get accept := val
    rw [hv,tape]
    have rev := FamilyStored.frequency_reverse (A:=fun _ : I => Bool) (List.ofFn y.val.2).get accept
    rw [List.ofFn_get] at rev
    rw [← rev,FamilyStored.frequency_reverse]
    exact acc event
  have amount : z.val.length ≤ (0+1)*(P.baseAt D U p ε q)^266 := by
    rw [len,Nat.zero_add,one_mul]
    exact num
  have price : a.cost ≤ 1 * (P.baseAt D U p ε q)^1100 := by
    simpa only [Nat.mul_zero,Nat.zero_add,one_pow] using
      P.frequencyAt_price io ko js D U q (X:=P.baseAt D U p ε q) (H:=0)
        z.val.get hd hu live po event src (Nat.le_add_left _ _) amount
  exact (Raw.combine_query (X:=P.baseAt D U p ε q) (C:=1) (p:=e) (t:=2^max d q) big Nat.one_le_two_pow
    (printed.trans_eq (one_mul _).symm) price).trans_eq (one_mul _)

end ThresholdCounting.Mixed.MixedInput
