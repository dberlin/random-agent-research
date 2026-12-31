module

public import CertifiedFamilyFraction
public import CertifiedPreparedFamily

@[expose] public section
namespace ThresholdCounting.Certified.Cache
open ProductPanel Records Families Finset

private lemma include_query {H Y p r c : ℕ} (big : 2 ≤ Y) (large : 100 ≤ p)
    (build : r ≤ (H+1)^60 * Y^p) (query : c ≤ (H+1)^60 * Y^100) :
    r+c ≤ (H+1)^60 * Y^(p+1) := by
  have h := query.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) large))
  rw [pow_succ Y p,← mul_assoc]
  exact (Nat.add_le_add build h).trans ((mul_two _).symm.le.trans (Nat.mul_le_mul_left _ big))

variable {I F : Type} {A : I → Type} [DecidableEq I] [∀ i, DecidableEq (A i)]
    [Fintype I] [∀ i, Fintype (A i)] [Fintype F] [DecidableEq F] [Nonempty F]
    {K : F → Type} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    {J : ∀ i, K i → Type} [∀ i k, Fintype (J i k)] {d : ℕ} {ε : ℚ}
    (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (io : Order I)
    (ko : ∀ i, Order (K i)) (js : ∀ i k, Order (J i k)) (fo : Order F)
    (f : ∀ i k, J i k → RationalTable A d) (a : ∀ i, K i → ℚ)
    (D U : ∀ i, K i → ℕ) (he : 0 < ε)

/-- Theorem 5 with literal output and later queries. The family index,
answer order and truth table are chosen after printing the common tape.
The cost covers preparing the tape plus one such query, not an event
mixing answers from several families. -/
theorem answer_families (hd : ∀ i, Clears (frac (f i) (a i)) (D i))
    (hu : ∀ i y k, (scores (cleared (frac (f i) (a i)) (D i)) y k).natAbs ≤ U i k)
    (hw : ∀ i b, 0 ≤ w i b) (total : ∀ i, ∑ b, w i b = 1) :
    let H := Fintype.card F
    let m := listLength (patterns K) H ε
    let Y := Panel.familySize w letters io ko js f a D U ε
    let out := computedFamilies ko fo U w letters io js f a D he
    let xs := (Panel.run w letters io ko js fo f a D U he).val
    0 < m ∧ out.val.length = m ∧ out.val = xs.map (Records.word letters io) ∧
    (∀ x ∈ xs, 0 < wordMass w x) ∧ out.cost ≤ (H+1)^60 * Y^(374410*2^d+2) ∧
    ∀ (i : F) (po : Order (K i → Bool)) (event : (K i → Bool) → Bool),
      let accept := event ∘ Families.answers f a i
      let r := askFamily letters io ko js fo f a i (truth (ko i) po event) out.val
      r.val = eventFrequency xs.get accept ∧ r.val ∈ Set.Icc (0 : ℚ) 1 ∧
      |r.val - eventMass w accept| ≤ ε ∧ out.cost + r.cost ≤ (H+1)^60 * Y^(374410*2^d+3) := by
  intro H m Y out xs
  obtain ⟨eq,fee⟩ := prepared_families ko fo U w letters io js f a D he hd hu hw total
  obtain ⟨enc,pos,len,supp,acc,_⟩ := families_printed w letters io ko js fo f a D U he hd hu hw total
  have tape : out.val = xs.map (Records.word letters io) := eq.trans enc
  have size : out.val.length = m := (congrArg List.length eq).trans len
  have hm : xs.length = m := by rw [tape,List.length_map] at size; exact size
  refine ⟨pos,size,tape,supp,fee,fun i po event => ?_⟩
  intro accept r
  have value : r.val = eventFrequency xs.get accept := by
    unfold r accept
    rw [tape,askFamily_val]
  rw [value]
  refine ⟨rfl,eventFrequency_mem (pos.trans_eq hm.symm) xs.get _,acc i event,?_⟩
  have raw : tableInputSize w letters io (ko i) (js i) (f i) (a i) ε ≤ Y := by
    have h : Panel.input w letters io (ko i) (js i) (f i) (a i) (D i) (U i) ε ≤
        Panel.largest w letters io ko js f a D U ε :=
      le_sup (f:=fun j => Panel.input w letters io (ko j) (js j) (f j) (a j) (D j) (U j) ε) (mem_univ i)
    unfold Panel.input at h
    unfold Y Panel.familySize
    omega
  have hp : patterns K ≤ Panel.widest U := by
    refine Finset.sup_le fun j _ => ?_
    have h := (panel_parameters (Panel.bits (U j))).1
    rw [Fintype.card_fun,Fintype.card_bool] at h
    exact h.trans (le_sup (f:=fun z => PanelCost.size (Panel.bits (U z))) (mem_univ j))
  apply include_query (p:=374410*2^d+2) ((tis_two w letters io (ko i) (js i) (f i) (a i) ε).trans raw)
    (by have := Nat.one_le_two_pow (n:=d); omega) fee
  unfold r
  rw [tape]
  exact askFamily_price letters io ko js fo f a i po event he w raw
    (hp.trans (by unfold Y Panel.familySize; omega)) (by unfold Y Panel.familySize; omega) xs hm

end ThresholdCounting.Certified.Cache
