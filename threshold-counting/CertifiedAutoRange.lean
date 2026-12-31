module

public import CertifiedScale

@[expose] public section
namespace ThresholdCounting.Certified.Automatic
open Finset ProductPanel Counted
variable {I K : Type} {A : I → Type} {J : K → Type} {d : ℕ}
    [DecidableEq I] [∀ i, Fintype (A i)] [∀ i, Fintype (J i)]
    (f : ∀ i, J i → RationalTable A d) (a : K → ℚ) (D : K → ℕ)

/-- Include the constant −a even if the list of tables is empty. -/
def term (i : K) : Option (J i) → ℕ
  | none => magnitude (D i) (-(a i))
  | some j => localMax (f i j) (D i)

def ranges (i : K) := ∑ j, term f a D i j

/-- A sound certificate for the existing supplied-multiplier program.
It holds on every word, including words with zero probability. -/
theorem ranges_valid (x : Word A) (i : K) :
    (scores (cleared (frac f a) D) x i).natAbs ≤ ranges f a D i := by
  rw [← Nat.cast_le (α := ℤ),Int.natCast_natAbs,scores,ranges,Nat.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [← Int.natCast_natAbs,Nat.cast_le]
  change magnitude (D i) ((frac f a i j).value x) ≤ _
  cases j with
  | none =>
    have h : (frac f a i none).value x = -(a i) := by
      simp only [frac,withThreshold,LocalFraction.value,Int.cast_neg,neg_div,Rat.num_div_den]
    rw [h]; exact le_rfl
  | some j =>
    change magnitude (D i) ((f i j).fraction.value x) ≤ localMax (f i j) (D i)
    rw [RationalTable.fraction_value]
    exact le_sup (f:=fun r => magnitude (D i) ((f i j).entry r))
      (mem_univ (fun s : (f i j).scope => x s.val))

variable (letters : ∀ i, Roster (A i)) (io : Order I) (js : ∀ i, Order (J i))

def readTerm (i : K) : Option (J i) → Counted ℕ
  | none => do
    tick (scalarBits (a i))
    let q ← cneg (a i)
    readMagnitude 0 (D i) q
  | some j => scanMax letters io (f i j) (D i)

def compute (i : K) : Counted ℕ := do
  tick (2 * (options js i).items.length)
  csumN (readTerm f a D letters io i) (options js i).items

omit [∀ i, Fintype (J i)] in
lemma readTerm_val [∀ i, DecidableEq (A i)] (i : K) (j : Option (J i)) :
    (readTerm f a D letters io i j).val = term f a D i j := by
  cases j with
  | none => rfl
  | some j => exact scanMax_val letters io (f i j) (D i)

lemma compute_val [∀ i, DecidableEq (A i)] (i : K) :
    (compute f a D letters io js i).val = ranges f a D i := by
  simp only [compute,bind_val,csumN_val,readTerm_val]
  exact (options js i).sum_eq' _

variable [Fintype K] {L : ℕ}

omit [Fintype K] [∀ i, Fintype (J i)] in
lemma option_length (i : K) (hj : (js i).items.length ≤ L) :
    (options js i).items.length ≤ L+1 := by simpa [options] using hj

lemma ranges_le (i : K) (hd : scalarBits (D i : ℚ) ≤ L) (ht : tableBits f a ≤ L)
    (hj : (js i).items.length ≤ L) : ranges f a D i ≤ 2^(L+1+(L+L)) := by
  have hv := (tableV_le f a i).trans ht
  have term_le (o : Option (J i)) : term f a D i o ≤ 2^(L+L) := by
    cases o with
    | none =>
      apply magnitude_le hd
      rw [scalarBits_neg]
      exact (Nat.le_add_right _ _).trans hv
    | some j =>
      have := (bits_le_tableV f a i j).trans hv
      exact localMax_le (f i j) hd (by omega)
  rw [ranges,← (options js i).sum_eq',pow_add]
  exact (List.sum_map_le_mul _ _ (c:=2^(L+L)) fun o _ => term_le o).trans
    (Nat.mul_le_mul_right _ ((option_length js i hj).trans Nat.lt_two_pow_self.le))

abbrev termPrice (L : ℕ) := scanPrice L + (L + ((L+3)^2 + entryPrice L))
abbrev scorePrice (L : ℕ) := 2*(L+1) + (L+1)*(termPrice L + opB (L+1+(L+L)))

lemma compute_cost [Fintype I] [∀ i, DecidableEq (A i)] (i : K)
    (hd : scalarBits (D i : ℚ) ≤ L) (ht : tableBits f a ≤ L)
    (hj : (js i).items.length ≤ L) (hi : Fintype.card I ≤ L)
    (ha : ∀ i, (letters i).items.length ≤ L) :
    (compute f a D letters io js i).cost ≤ scorePrice L := by
  have hv := (tableV_le f a i).trans ht
  have hl := option_length js i hj
  simp only [compute,bind_cost,tick_cost]
  refine Nat.add_le_add (Nat.mul_le_mul_left _ hl) ?_
  refine (csumN_cost _ _ (c:=termPrice L) (G:=L+1+(L+L)) (fun j _ => ?_) ?_).trans
    (Nat.mul_le_mul_right _ hl)
  · cases j with
    | none =>
      have hq : scalarBits (a i) ≤ L := (Nat.le_add_right _ _).trans hv
      have fee := readMagnitude_cost (addr:=0) hd ((scalarBits_neg _).le.trans hq) (Nat.zero_le _)
      simp only [readTerm,bind_cost,tick_cost,cneg_cost,cneg_val,opCost,scalarBits_zero]
      have op : (scalarBits (a i) + 2 + 1)^2 ≤ (L+3)^2 := Nat.pow_le_pow_left (by omega) 2
      exact (Nat.add_le_add hq (Nat.add_le_add op fee)).trans (Nat.le_add_left _ _)
    | some j =>
      have := (bits_le_tableV f a i j).trans hv
      exact (scanMax_cost letters io (f i j) hd (by omega) hi ha).trans (Nat.le_add_right _ _)
  · simp only [readTerm_val]
    rw [(options js i).sum_eq']
    exact ranges_le f a D js i hd ht hj

end ThresholdCounting.Certified.Automatic
