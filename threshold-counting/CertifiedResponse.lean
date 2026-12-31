module

public import CertifiedEvent
public import CertifiedPrepared

@[expose] public section
namespace ThresholdCounting.Certified.Cache
open Counted Finset ProductPanel Records EmpiricalAnswer

private lemma fraction_price {X k p m : ℕ} (big : 2 ≤ X) (hk : k ≤ X) (hp : p ≤ X)
    (hm : m ≤ X^266) : fractionB m (p*(4*k+8)) ≤ X^1000 := by
  have : Fact (2 ≤ X) := ⟨big⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 k 1 0 := ⟨by simpa using hk⟩
  have : Pw X 1 p 1 0 := ⟨by simpa using hp⟩
  have : Pw X 1 m 266 0 := ⟨by simpa only [pow_zero,mul_one] using hm⟩
  unfold fractionB EmpiricalAnswer.scanB sumB
  exact Pw.bound1 X _ big (by decide)

variable {I K : Type} {A : I → Type} {J : K → Type} [DecidableEq I] [Fintype I]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [Fintype K] [DecidableEq K]
    [∀ k, Fintype (J k)] {d : ℕ} {ε : ℚ}
    (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (io : Order I)
    (ko : Order K) (js : ∀ k, Order (J k))
    (f : ∀ k, J k → RationalTable A d) (a : K → ℚ) (D U : K → ℕ) (he : 0 < ε)

omit [∀ i, DecidableEq (A i)] [∀ k, Fintype (J k)] in
private lemma count_bound :
    let L := 2 * tableInputSize w letters io ko js f a ε + certificateSize D U
    let b := fun i => extraBits (U i)
    CScore.ecount io ko b he ≤ (L + ⌈1/ε⌉₊ + PanelCost.size b)^266 := by
  intro L b
  have raw : tableInputSize w letters io ko js f a ε ≤ L := by unfold L; omega
  have ck := (tis_ko w letters io ko js f a ε).trans raw
  have sum : ∑ i, b i ≤ L^2 := by
    have each (i : K) : b i ≤ L := by
      have := certificate_le D U i
      unfold L b
      omega
    refine (sum_le_sum (s:=univ) fun i _ => each i).trans ?_
    rw [sum_const,card_univ,smul_eq_mul,sq]
    exact Nat.mul_le_mul_right _ (ko.length.ge.trans ck)
  exact CScore.ecount_le io ko (termOrder ko js) b he L ((tis_two w letters io ko js f a ε).trans raw)
    ((tis_io w letters io ko js f a ε).trans raw) ck ((tis_len w letters io ko js f a ε).trans raw)
    ((tis_eps w letters io ko js f a ε).trans raw) sum (Nat.zero_le _) (Nat.zero_le _)

/-- Theorem 1 with supplied score bounds. A single query-independent
binary tape answers every subsequent explicit Boolean table. The second
cost includes even the repeated table scans and the rational reduction. -/
theorem answer_tables (hd : Clears (frac f a) D)
    (hu : ∀ y k, (scores (cleared (frac f a) D) y k).natAbs ≤ U k)
    (hw : ∀ i b, 0 ≤ w i b) (total : ∀ i, ∑ b, w i b = 1) :
    let L := 2 * tableInputSize w letters io ko js f a ε + certificateSize D U
    let X := L + ⌈1/ε⌉₊ + PanelCost.size (fun i => extraBits (U i))
    let out := computed w letters io ko js f a D U he
    let xs := (tablesRun letters io f a w ko js D U he).val.1
    let test := comparisons RationalTable.value f a
    0 < out.val.length ∧ (∀ j, 0 < wordMass w (xs j)) ∧
    out.val = List.ofFn (fun j => row letters io ko (xs j,test (xs j))) ∧
    out.cost ≤ X^(2*(18620*2^d)+2) ∧
    ∀ (po : Order (K → Bool)) (event : (K → Bool) → Bool),
      let r := ask ko.items.length (truth ko po event) out.val
      r.val = eventFrequency xs (event ∘ test) ∧ r.val ∈ Set.Icc (0 : ℚ) 1 ∧
      |r.val - eventMass w (event ∘ test)| ≤ ε ∧ out.cost + r.cost ≤ X^(2*(18620*2^d)+3) := by
  intro L X out xs test
  obtain ⟨eq,fee⟩ := prepared_tables w letters io ko js f a D U he hd hu hw total
  obtain ⟨enc,supp,acc⟩ := publish_spec w letters io ko js f a D U he hd hu hw total
  obtain ⟨pos,len,_⟩ := publish_cost w letters io ko js f a D U he hd hu hw total
  have tape : out.val = List.ofFn (fun j => row letters io ko (xs j,test (xs j))) := eq.trans enc
  have size := (congrArg List.length eq).trans len
  refine ⟨pos.trans_eq size.symm,supp,tape,fee,fun po event => ?_⟩
  intro r
  have value : r.val = eventFrequency xs (event ∘ test) := by
    unfold r
    rw [tape,ask_value]
  rw [value]
  refine ⟨rfl,eventFrequency_mem pos xs _,(acc event).trans (by linarith),?_⟩
  have raw : tableInputSize w letters io ko js f a ε ≤ X := by unfold X L; omega
  have big := (tis_two w letters io ko js f a ε).trans raw
  have hk := (tis_ko w letters io ko js f a ε).trans raw
  have hp : (truth ko po event).length ≤ X := by
    rw [truth,List.length_map,po.length]
    exact (panel_parameters (fun i => extraBits (U i))).1.trans (Nat.le_add_left _ _)
  have hm := size.le.trans (power_base (y:=X) (count_bound w letters io ko js f a D U he) rfl)
  have price := (ask_cost ko.items.length (truth ko po event) out.val).trans
    (fraction_price big hk hp hm)
  exact add_pass big fee price (by have := Nat.one_le_two_pow (n:=d); omega)

end ThresholdCounting.Certified.Cache
