module
public import MixedRawList
public import MixedRawQueryCost

@[expose] public section
namespace ThresholdCounting.Mixed.Raw
open Counted ProductPanel ParityScope MixedInput Certified.Records

variable {I : Type}

private lemma frequency_ofFn {m : ℕ} (xs : Fin m → Bits I) (accept : Bits I → Bool) :
    eventFrequency (List.ofFn xs).get accept = eventFrequency xs accept := by
  let g (n : ℕ) (x : Bits I) := if accept x then (n : ℚ)⁻¹ else 0
  have hf (l : List (Bits I)) : eventFrequency l.get accept = (l.map (g l.length)).sum := by
    rw [eventFrequency,← List.sum_ofFn]
    change (List.ofFn (g l.length ∘ l.get)).sum = _
    rw [← List.map_ofFn,List.ofFn_get]
  rw [hf,List.length_ofFn,List.map_ofFn,List.sum_ofFn]
  rfl

variable {K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
  {J : K → Type} [∀ i, Fintype (J i)] {d R : ℕ} (P : MixedInput I K J d)
  (io : Order I) (ko : Order K) (js : ∀ i, Order (J i)) (q : ℕ)
  (O : MeanOracle R) {p : I → ℚ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) {ε : ℚ} (he : 0 < ε)

/-- Theorem 6, including one Boolean query chosen after the list has been
published. The answer is an exact rational empirical probability on that
same list. Only list construction uses the bounded-read mean hypothesis. -/
theorem raw_answer (read : P.ReadBound ko q R) (hr : ε ≤ 1) :
    let z := run P io ko js q O hp he
    let X := P.mixedSize p ε q + ⌈1/ε⌉₊ + PanelCost.size (P.width ko)
    0 < z.val.length ∧ z.val.length = P.len io ko he ∧
    (∀ x ∈ z.val, 0 < wordMass (bitLaw p) x) ∧
    z.cost ≤ X^((mixedExpo O+1400)*2^max d q) ∧
    ∀ (po : Order (K → Bool)) (event : (K → Bool) → Bool),
      let a := query P io ko js q z.val (truth ko po event)
      let accept := event ∘ P.answer
      a.val = eventFrequency z.val.get accept ∧ a.val ∈ Set.Icc (0 : ℚ) 1 ∧
      |a.val - eventMass (bitLaw p) accept| ≤ ε/2 ∧
      z.cost + a.cost ≤ X^((mixedExpo O+1400+1101)*2^max d q) := by
  intro z X
  obtain ⟨⟨xs,enc,pos,supp,acc⟩,fee⟩ := raw_list P io ko js q O hp he read hr
  have tape : z.val = List.ofFn xs := enc
  have len : z.val.length = P.len io ko he := by rw [tape,List.length_ofFn]
  have live := pos.trans_eq len.symm
  refine ⟨live,len,?_,fee,fun po event => ?_⟩
  · intro x hx
    rw [tape] at hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    exact supp j
  intro a accept
  have val : a.val = eventFrequency z.val.get accept := query_value P io ko js q _ po event
  rw [val]
  refine ⟨rfl,eventFrequency_mem live _ _,?_,?_⟩
  · rw [tape,frequency_ofFn]
    exact acc event
  have raw : P.normSize q ≤ X := by unfold X mixedSize; omega
  have width : PanelCost.size (P.width ko) ≤ X := Nat.le_add_left _ _
  have amount : z.val.length ≤ (0+1)*X^266 := by
    unfold X
    rw [len,Nat.zero_add,one_mul]
    exact P.len_le ko io js p q he
  have cost : a.cost ≤ 1 * X^1100 := by
    simpa only [Nat.mul_zero,Nat.zero_add,one_pow] using
      query_bound P io ko js q z.val po event raw width amount
  exact (combine_query (C:=1) (p:=mixedExpo O+1400) (t:=2^max d q) (P.nL_two raw)
    Nat.one_le_two_pow (fee.trans_eq (one_mul _).symm) cost).trans_eq
      (one_mul _)

end ThresholdCounting.Mixed.Raw
