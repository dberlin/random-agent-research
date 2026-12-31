module
public import MixedCertifiedQuery
public import MixedCertifiedFamilyClock
public import MixedRawQueryCost
public import FamilyStored

@[expose] public section
namespace ThresholdCounting.Mixed.CertifiedFamilies
open Counted Finset ParityScope ProductPanel MixedInput Certified.Records

private lemma extend_length {X H m e : ℕ} (hx : 2 ≤ X) (he : 30 ≤ e)
    (bound : m ≤ (H+1)*X^30) : m ≤ (H+1)*X^e :=
  bound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
    (lt_of_lt_of_le (by decide : 0 < 2) hx) he))

variable {I F : Type} [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F]
  {K : F → Type} [∀ f, Fintype (K f)] [∀ f, DecidableEq (K f)]
  {J : ∀ f, K f → Type} [∀ f k, Fintype (J f k)] {d R : ℕ}
  (P : ∀ f, MixedInput I (K f) (J f) d) (O : MeanOracle R) (io : Order I)
  (ko : ∀ f, Order (K f)) (js : ∀ f k, Order (J f k)) (D U : ∀ f, K f → ℕ)
  (fo : Order F) {p : I → ℚ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (q : ℕ) {ε : ℚ} (he : 0 < ε)

/-- The selected family and its certificate are located before the exact
empirical query. Neither the product law nor the mean oracle is read. -/
def reply (f : F) (xs : List (Bits I)) (table : Query) : Counted ℚ := do
  tick (10*fo.items.length)
  (P f).frequencyAt io (ko f) (js f) (D f) (U f) q xs.get table

/-- The separate-family corollary with individual clearing, range and
read promises. The same ordered sample answers every query, with the
polynomial in H still outside the exponential degree dependence. -/
theorem certified_replies [Nonempty F] (valid : ValidAt P ko D U q R) (hr : ε ≤ 1) :
    let z := run P O io ko js D U fo hp q he
    let H := Fintype.card F
    let X := (univ.sup fun f => (P f).sizeAt (D f) (U f) p ε q) +
      (univ.sup fun f => PanelCost.size (bitsAt (U f))) + ⌈1/ε⌉₊
    0 < z.val.length ∧ z.val.length = Families.listLength (Families.patterns K) H ε ∧
    (∀ x ∈ z.val, 0 < wordMass (bitLaw p) x) ∧
    z.cost ≤ (H+1)^60 * X^((famExpo O+20)*2^max d q) ∧
    ∀ (f : F) (po : Order (K f → Bool)) (event : (K f → Bool) → Bool),
      let out := reply P io ko js D U fo q f z.val (truth (ko f) po event)
      let accept := event ∘ (P f).answer
      out.val = eventFrequency z.val.get accept ∧ out.val ∈ Set.Icc (0:ℚ) 1 ∧
      |out.val - eventMass (bitLaw p) accept| ≤ ε ∧
      z.cost + out.cost ≤ (H+1)^60 * X^((famExpo O+20+1101)*2^max d q) := by
  intro z H X
  obtain ⟨tape,supp,acc⟩ := list_spec P O io ko js D U fo hp q he valid hr
  have fee := run_cost P O io ko js D U fo hp q he valid hr
  have len : z.val.length = Families.listLength (Families.patterns K) H ε := by
    unfold z
    rw [tape,List.length_reverse,List.length_ofFn]
  obtain ⟨i⟩ := ‹Nonempty F›
  have hpats : 0 < Families.patterns K :=
    lt_of_lt_of_le (by positivity) (FamilySetup.count_bound (K:=K) i)
  have live := (Families.listLength_pos he hpats).trans_eq len.symm
  refine ⟨live,len,?_,fee,fun f po event => ?_⟩
  · intro x hx
    unfold z at hx
    rw [tape,List.mem_reverse] at hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    exact supp j
  intro out accept
  obtain ⟨val,unit,_⟩ := (P f).frequencyAt_spec io (ko f) (js f) (D f) (U f) q z.val.get
    (valid.clears f) (valid.range f) live po event
  refine ⟨val,unit,?_,?_⟩
  · have hv : out.val = eventFrequency z.val.get accept := val
    rw [hv]
    unfold z
    rw [tape,FamilyStored.frequency_reverse]
    exact acc f event
  have src : (P f).sourceSize (D f) (U f) q ≤ X := by
    have le := le_sup (f:=fun g => (P g).sizeAt (D g) (U g) p ε q) (mem_univ f)
    have part : (P f).sourceSize (D f) (U f) q ≤ (P f).sizeAt (D f) (U f) p ε q := by
      unfold sourceSize sizeAt mixedSize; omega
    unfold X; omega
  have width (g : F) : PanelCost.size (bitsAt (U g)) ≤ X := by
    have le := le_sup (f:=fun j => PanelCost.size (bitsAt (U j))) (mem_univ g)
    unfold X; omega
  have big := (P f).nL_two ((Nat.le_add_right _ _).trans src)
  have patterns : Families.patterns K ≤ X := by
    refine Finset.sup_le fun g _ => ?_
    have := (panel_parameters (bitsAt (U g))).1
    rw [Fintype.card_fun,Fintype.card_bool] at this
    exact this.trans (width g)
  have amount : z.val.length ≤ (H+1)*X^266 := by
    rw [len]
    refine extend_length (X:=X) (H:=H) (e:=266) big (by decide) ?_
    exact (listLength_le he _ _).trans
      (fam_m_le big patterns (show ⌈1/ε⌉₊ ≤ X from Nat.le_add_left _ _))
  have cost : out.cost ≤ (H+1)^60 * X^1100 := by
    simp only [out,reply,bind_cost,tick_cost,fo.length]
    exact (P f).frequencyAt_price io (ko f) (js f) (D f) (U f) q z.val.get
      (valid.clears f) (valid.range f) live po event src (width f) amount
  exact Raw.combine_query big Nat.one_le_two_pow fee cost

end ThresholdCounting.Mixed.CertifiedFamilies
