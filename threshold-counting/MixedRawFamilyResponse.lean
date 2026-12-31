module
public import MixedRawFamilies
public import MixedRawQueryCost
public import FamilyStored

@[expose] public section
namespace ThresholdCounting.Mixed.Raw
open Counted ProductPanel ParityScope MixedInput Certified.Records Finset

variable {I F : Type} [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F]
  {K : F → Type} [∀ f, Fintype (K f)] [∀ f, DecidableEq (K f)]
  {J : ∀ f, K f → Type} [∀ f k, Fintype (J f k)] {d R : ℕ}
  (P : ∀ f, MixedInput I (K f) (J f) d) (O : MeanOracle R) (io : Order I) (ko : ∀ f, Order (K f))
  (js : ∀ f k, Order (J f k)) (fo : Order F) {p : I → ℚ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
  (q : ℕ) {ε : ℚ} (he : 0 < ε)

private lemma raise_cap {H X m r s : ℕ} (big : 2 ≤ X) (le : r ≤ s)
    (cap : m ≤ (H+1)*X^r) : m ≤ (H+1)*X^s :=
  cap.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
    (lt_of_lt_of_le (by decide : 0 < 2) big) le))

/-- Fetch the requested family's input and order records once. The
subsequent scan never requests a score from any other family. -/
def queryFamily (f : F) (xs : List (Bits I)) (table : Query) : Counted ℚ := do
  tick (10*fo.items.length)
  query (P f) io (ko f) (js f) q xs table

/-- Separate families corollary of Theorem 6, with an explicit query to
the returned list, in storage order. The two input maxima remain separate;
there is no joint-event or product-width claim across families. -/
theorem raw_family_answer [Nonempty F] (read : ∀ f, (P f).ReadBound (ko f) q R) (hr : ε ≤ 1) :
    let z := together P O io ko js fo hp q he
    let H := Fintype.card F
    let X := (univ.sup fun f => (P f).mixedSize p ε q) +
      (univ.sup fun f => PanelCost.size ((P f).width (ko f))) + ⌈1/ε⌉₊
    0 < z.val.length ∧ z.val.length = Families.listLength (Families.patterns K) H ε ∧
    (∀ x ∈ z.val, 0 < wordMass (bitLaw p) x) ∧
    z.cost ≤ (H+1)^60 * X^((famExpo O+9)*2^max d q) ∧
    ∀ (f : F) (po : Order (K f → Bool)) (event : (K f → Bool) → Bool),
      let a := queryFamily P io ko js fo q f z.val (truth (ko f) po event)
      let accept := event ∘ (P f).answer
      a.val = eventFrequency z.val.get accept ∧ a.val ∈ Set.Icc (0 : ℚ) 1 ∧
      |a.val - eventMass (bitLaw p) accept| ≤ ε ∧
      z.cost + a.cost ≤ (H+1)^60 * X^((famExpo O+9+1101)*2^max d q) := by
  intro z H X
  obtain ⟨⟨xs,enc,supp,acc⟩,fee⟩ := raw_families P O io ko js fo hp q he read hr
  have tape : z.val = (List.ofFn xs).reverse := enc
  have len : z.val.length = Families.listLength (Families.patterns K) H ε := by
    rw [tape,List.length_reverse,List.length_ofFn]
  obtain ⟨i⟩ := ‹Nonempty F›
  have hpats : 0 < Families.patterns K :=
    lt_of_lt_of_le (by positivity) (FamilySetup.count_bound (K:=K) i)
  have live := (Families.listLength_pos he hpats).trans_eq len.symm
  refine ⟨live,len,?_,fee,fun f po event => ?_⟩
  · intro x hx
    rw [tape,List.mem_reverse] at hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    exact supp j
  intro a accept
  have val : a.val = eventFrequency z.val.get accept := by
    simp only [a,queryFamily,bind_val,query_value,accept]
  rw [val]
  refine ⟨rfl,eventFrequency_mem live _ _,?_,?_⟩
  · rw [tape,FamilyStored.frequency_reverse]
    exact acc f event
  have raw : (P f).normSize q ≤ X := by
    have le := le_sup (f:=fun g => (P g).mixedSize p ε q) (mem_univ f)
    have direct : (P f).normSize q ≤ (P f).mixedSize p ε q := by unfold mixedSize; omega
    unfold X; omega
  have width (g : F) : PanelCost.size ((P g).width (ko g)) ≤ X := by
    have le := le_sup (f:=fun j => PanelCost.size ((P j).width (ko j))) (mem_univ g)
    unfold X; omega
  have big := (P f).nL_two raw
  have amount : z.val.length ≤ (H+1)*X^266 := by
    rw [len]
    apply raise_cap (H:=H) (X:=X) big (by decide : 30 ≤ 266)
    exact (listLength_le he _ _).trans
      (fam_m_le big (patterns_le P ko width) (show ⌈1/ε⌉₊ ≤ X from Nat.le_add_left _ _))
  have cost : a.cost ≤ (H+1)^60 * X^1100 := by
    simp only [a,queryFamily,bind_cost,tick_cost,fo.length]
    exact query_bound (P f) io (ko f) (js f) q z.val po event raw (width f) amount
  exact combine_query big Nat.one_le_two_pow fee cost

end ThresholdCounting.Mixed.Raw
