module

public import CertifiedRecords
public import CertifiedTables

@[expose] public section
namespace ThresholdCounting.Certified.Records
open ProductPanel Counted Finset

lemma fixed_sum {α β : Type} (xs : List α) (f : α → β) (size : β → ℕ) (w : ℕ)
    (h : ∀ x, size (f x) = w) : ((xs.map f).map size).sum = xs.length * w := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.map_cons,List.map_cons,List.sum_cons,h,ih,List.length_cons,Nat.succ_mul,add_comm]

private lemma factor_power {m x e a b : ℕ} (bound : m ≤ x^e) (split : e = a*b) :
    m ≤ (x^a)^b := by
  rw [← pow_mul,← split]
  exact bound

private lemma print_bounds {X m w : ℕ} (big : 2 ≤ X) (hm : m ≤ X^266) (hw : w ≤ X^2+X) :
    m*w ≤ X^270 ∧ SizedRun.storeReads m + m*(m+m+(X*(X+X+1)+X*(X+1))+1) ≤ X^1002 := by
  have : Fact (2 ≤ X) := ⟨big⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 X 1 0 := ⟨by simp⟩
  have : Pw X 1 m 266 0 := ⟨by simpa only [pow_zero,mul_one] using hm⟩
  have cap := factor_power (a := 133) (b := 2) hm (by decide)
  have read := SizedRun.storeReads_poly big cap
  have : Pw X 1 (SizedRun.storeReads m) 1000 0 := ⟨by simpa only [pow_zero,mul_one] using read⟩
  exact ⟨(Nat.mul_le_mul_left m hw).trans (Pw.bound1 X _ big (by decide)),Pw.bound1 X _ big (by decide)⟩

lemma add_pass {X r s p b : ℕ} (big : 2 ≤ X) (h : r ≤ X^p) (hs : s ≤ X^b) (le : b ≤ p) :
    r + s ≤ X^(p+1) := by
  rw [pow_succ]
  exact (Nat.add_le_add h (hs.trans (Nat.pow_le_pow_right (by omega) le))).trans
    ((mul_two _).symm.le.trans (Nat.mul_le_mul_left _ big))

lemma power_base {n x y e : ℕ} (h : n ≤ x^e) (eq : x = y) : n ≤ y^e :=
  h.trans (Nat.pow_le_pow_left eq.le e)

variable {I K : Type} {A : I → Type} {J : K → Type} [DecidableEq I] [Fintype I]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [Fintype K] [DecidableEq K]
    [∀ k, Fintype (J k)] {d : ℕ} {ε : ℚ}
    (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (io : Order I)
    (ko : Order K) (js : ∀ k, Order (J k))
    (f : ∀ k, J k → RationalTable A d) (a : K → ℚ) (D U : K → ℕ) (he : 0 < ε)

def publish := (tablesRun letters io f a w ko js D U he).readout (emit letters io ko)

/-- The emitted list encodes every supported word together with its actual
answer, in the very order used by `tables` for all empirical probabilities. -/
theorem publish_spec (hd : Clears (frac f a) D)
    (hu : ∀ y k, (scores (cleared (frac f a) D) y k).natAbs ≤ U k)
    (hw : ∀ i b, 0 ≤ w i b) (total : ∀ i, ∑ b, w i b = 1) :
    let out := publish w letters io ko js f a D U he
    let xs := (tablesRun letters io f a w ko js D U he).val.1
    let test := comparisons RationalTable.value f a
    out.val = List.ofFn (fun j => row letters io ko (xs j,test (xs j))) ∧
    (∀ j, 0 < wordMass w (xs j)) ∧ ∀ event : (K → Bool) → Bool,
      |eventFrequency xs (event ∘ test) - eventMass w (event ∘ test)| ≤ 3*ε/4 := by
  obtain ⟨_,supp,ans,acc,_⟩ := tables letters io f a w ko js D U hd hu hw total he
  refine ⟨?_,supp,fun event => (acc event).2⟩
  simp only [publish,SizedRun.readout_eq,bind_val,emit_val]
  exact congrArg List.ofFn (funext fun j => congrArg
    (fun y => row letters io ko ((tablesRun letters io f a w ko js D U he).val.1 j,y))
    (funext (ans j)))

/-- Exact encoded payload, its degree-independent polynomial bound and the
complete time including printing. The certificate arrays enter L in bits. -/
theorem publish_cost (hd : Clears (frac f a) D)
    (hu : ∀ y k, (scores (cleared (frac f a) D) y k).natAbs ≤ U k)
    (hw : ∀ i b, 0 ≤ w i b) (total : ∀ i, ∑ b, w i b = 1) :
    let L := 2 * tableInputSize w letters io ko js f a ε + certificateSize D U
    let X := L + ⌈1/ε⌉₊ + PanelCost.size (fun i => extraBits (U i))
    let m := CScore.ecount io ko (fun i => extraBits (U i)) he
    let out := publish w letters io ko js f a D U he
    0 < m ∧ out.val.length = m ∧
    (out.val.map rowBits).sum = m * (width letters io + ko.items.length) ∧
    (out.val.map rowBits).sum ≤ X^270 ∧ out.cost ≤ X^(2*(18620*2^d)+1) := by
  intro L X m out
  have raw : tableInputSize w letters io ko js f a ε ≤ L := by unfold L; omega
  have big := (tis_two w letters io ko js f a ε).trans raw
  have cv := (tis_io w letters io ko js f a ε).trans raw
  have ck := (tis_ko w letters io ko js f a ε).trans raw
  have sum : ∑ i, extraBits (U i) ≤ L^2 := by
    have each (i : K) : extraBits (U i) ≤ L := by
      have := certificate_le D U i
      unfold L
      omega
    refine (sum_le_sum (s:=univ) fun i _ => each i).trans ?_
    rw [sum_const,card_univ,smul_eq_mul,sq]
    exact Nat.mul_le_mul_right _ (ko.length.ge.trans ck)
  have count := CScore.ecount_le io ko (termOrder ko js) (fun i => extraBits (U i))
    he L big cv ck ((tis_len w letters io ko js f a ε).trans raw)
    ((tis_eps w letters io ko js f a ε).trans raw) sum (Nat.zero_le _) (Nat.zero_le _)
  have bound := power_base (y:=X) count rfl
  have lx : L ≤ X := by unfold X; omega
  have hv := io.length.le.trans (cv.trans lx)
  have ha (i) := (tis_letters w letters io ko js f a ε i).trans (raw.trans lx)
  have hk := ck.trans lx
  obtain ⟨payload,fee⟩ := print_bounds (big.trans lx) bound
    (Nat.add_le_add (width_le letters io hv ha) hk)
  obtain ⟨pos,_,_,_,cost⟩ := tables letters io f a w ko js D U hd hu hw total he
  have eq : (out.val.map rowBits).sum = m * (width letters io + ko.items.length) := by
    rw [(publish_spec w letters io ko js f a D U he hd hu hw total).1]
    rw [List.map_ofFn,List.sum_ofFn]
    simp only [Function.comp_apply,row_size,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,m]
  refine ⟨pos,?_,eq,eq.le.trans payload,?_⟩
  · rw [(publish_spec w letters io ko js f a D U he hd hu hw total).1,List.length_ofFn]
  · simp only [out,publish,SizedRun.readout_eq,bind_cost]
    exact add_pass (big.trans lx) cost ((emit_cost letters io ko hv ha hk m _).trans fee)
      (by have := Nat.one_le_two_pow (n:=d); omega)

end ThresholdCounting.Certified.Records
