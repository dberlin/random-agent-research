module

public import SamplingWidth
public import InvocationWidth

@[expose] public section

namespace ThresholdCounting.ProductPanel
open Finset

namespace PanelCost

variable {K : Type} [DecidableEq K] {b : K → ℕ}

private lemma sum_bound {α : Type} (l : List α) (f : α → ℕ) (N : ℕ)
    (h : ∀ x, f x ≤ N) : (l.map f).sum ≤ l.length * N := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm _ N]
    exact Nat.add_le_add (h x) ih

variable [Fintype K] {ε : ℚ}

theorem boxes_length (o : Order K) (b : K → ℕ) :
    (boxes b o.items).length = Fintype.card (Box b) := by
  have len (l : List K) : (boxes b l).length = (l.map fun i => 2*(b i+2)-1).prod := by
    induction l with
    | nil => simp [boxes]
    | cons i l ih =>
      have block : (blocks (b i)).length = 2*(b i+2)-1 := by
        simp [blocks,List.product]; omega
      simp only [boxes,List.length_flatMap,List.map_cons,List.prod_cons,List.length_map,block,
        List.map_const',List.sum_replicate,smul_eq_mul,ih,mul_comm]
  rw [len,← List.prod_toFinset _ o.unique,o.complete,box_card]

def size (b : K → ℕ) := ∏ i, (b i + 2)

def grid (B E : ℕ) := 8 * B^8 * E

def draws (S B E : ℕ) :=
  let k := 4 * (S+1) * grid B E
  let q := 32 * (grid B E)^2
  B^2 * (k * (32*(k+1)^2 * q))

private lemma inverse (b : K → ℕ) (he : 0 < ε) :
    (accuracy b ε)⁻¹ ≤ (grid (size b) ⌈ε⁻¹⌉₊ : ℝ) := by
  obtain ⟨a,c,d⟩ := panel_parameters b
  have a' : (Fintype.card (K → Bool) : ℝ) ≤ size b := by exact_mod_cast a
  have c' : (Fintype.card (Box b) : ℝ) ≤ (size b : ℝ)^2 := by exact_mod_cast c
  have d' : allowance b ≤ (size b : ℝ)^5 := by simpa [size] using d
  have e : (ε : ℝ)⁻¹ ≤ (⌈ε⁻¹⌉₊ : ℝ) := by exact_mod_cast Nat.le_ceil (ε⁻¹)
  have := allowance_pos b
  rw [accuracy,inv_div,div_eq_mul_inv]
  calc
    _ ≤ 8 * (size b : ℝ) * (size b : ℝ)^2 * (size b : ℝ)^5 * (⌈ε⁻¹⌉₊ : ℝ) := by gcongr
    _ = _ := by unfold grid; push_cast; ring

private lemma total (b : K → ℕ) (he : 0 < ε) :
    Fintype.card (Box b) * sampleCount (∑ i, b i) (accuracy b ε) ≤
      draws (∑ i, b i) (size b) ⌈ε⁻¹⌉₊ := by
  have bound := inverse b he
  have ha := accuracy_pos (show (0:ℝ) < ε by exact_mod_cast he) b
  have hk : primeCount (∑ i, b i) (accuracy b ε) ≤
      4 * ((∑ i, b i)+1) * grid (size b) ⌈ε⁻¹⌉₊ := by
    rw [primeCount,Nat.ceil_le,div_eq_mul_inv]; push_cast; gcongr
  have hq : shiftCount (accuracy b ε) ≤ 32 * (grid (size b) ⌈ε⁻¹⌉₊)^2 := by
    rw [shiftCount,Nat.ceil_le,div_eq_mul_inv,← inv_pow]; push_cast; gcongr
  have hc : Fintype.card (Box b) ≤ (size b)^2 := (panel_parameters b).2.1
  unfold sampleCount draws; dsimp only; gcongr

/-- Charge every generated occurrence, even when several primes or shifts
land at the same index, before either deduplication. -/
theorem enumeration (o : Order K) (b : K → ℕ) (he : 0 < ε) :
    let D := draws (∑ i, b i) (size b) ⌈ε⁻¹⌉₊
    ((boxes b o.items).map fun p => (raw p ε).length).sum ≤ D ∧
    (panelRoster o b he).items.length ≤ D := by
  refine ⟨le_trans ?_ (total b he),(panelRoster_size o b he).trans (total b he)⟩
  rw [← boxes_length o b]
  apply sum_bound
  intro p
  rw [raw]
  split
  · have ha := accuracy_pos (show (0:ℝ) < ε by exact_mod_cast he) b
    have hk : 0 < primeCount (∑ i, b i) (accuracy b ε) := Nat.ceil_pos.mpr (by positivity)
    have hq : 0 < shiftCount (accuracy b ε) := Nat.ceil_pos.mpr (by positivity)
    change 0 < sampleCount _ _
    unfold sampleCount; positivity
  · rw [cyclicList_eq,panelBias_cast]
    exact samplingList_length _ _ _

private lemma power (m : ℕ) : 2^(Nat.log 2 m + 1) ≤ (m+1)*2 := by
  rw [pow_succ]
  cases m with
  | zero => simp
  | succ m => exact Nat.mul_le_mul_right _ ((Nat.pow_log_le_self 2 (Nat.succ_ne_zero m)).trans (Nat.le_succ _))

def listCap (n d S B E : ℕ) :=
  ((4*B^2*E+1)*2 * (16 * ((draws S B E+1)*2) * ((n+1)*2)^2))^(2^(d+1))

/-- An input-only bound on the number of draws in each invocation.
In particular an unreduced encoding of the error does not inflate this bound. -/
theorem invocation {I U : Type} [DecidableEq I] {A : I → Type} {n d r : ℕ}
    {o : Order K} {he : 0 < ε} {roots : Tests b ε → Test A} {δ : ℚ}
    {us : Roster U} {tests : U → Test A}
    (call : Invocation n d (precision b ε) (panelRoster o b he) roots r δ us tests) :
    count n us.items.length δ ≤ listCap n d (∑ i, b i) (size b) ⌈ε⁻¹⌉₊ := by
  have hc : Fintype.card (Box b) ≤ (size b)^2 := (panel_parameters b).2.1
  have hi : ⌈1 / precision b ε⌉₊ ≤ 4*(size b)^2*⌈ε⁻¹⌉₊ := by
    rw [Nat.ceil_le,one_div,precision,inv_div,div_eq_mul_inv]
    have h := Nat.le_ceil (ε⁻¹)
    push_cast; gcongr
    exact_mod_cast hc
  have hh := (enumeration o b he).2
  refine (call.bounds (precision_pos b he)).2.2.2.trans ?_
  rw [listLimit,mul_comm (2^(d+1)),pow_mul,pow_add,BudgetPath.overhead,
    pow_add 2 (4 + _),pow_add 2 4,mul_comm 2 (Nat.log 2 n + 1),
    pow_mul 2 (Nat.log 2 n + 1),phasePrecision]
  unfold listCap
  have hρ := (power ⌈1 / precision b ε⌉₊).trans (Nat.mul_le_mul_right 2 (Nat.add_le_add_right hi 1))
  have hH := (power (panelRoster o b he).items.length).trans (Nat.mul_le_mul_right 2 (Nat.add_le_add_right hh 1))
  have hn := power n
  norm_num only [show (2:ℕ)^4 = 16 by decide]
  gcongr

end PanelCost
end ThresholdCounting.ProductPanel
