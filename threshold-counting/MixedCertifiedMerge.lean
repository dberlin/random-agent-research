module
public import MixedCertifiedScore

@[expose] public section
namespace ThresholdCounting.Mixed.MixedInput
open Counted Finset ParityScope ProductPanel
variable {I K : Type} [DecidableEq I] {J : K → Type} {d : ℕ}
  (P : MixedInput I K J d) (io : Order I) (ko : Order K) (D U : K → ℕ)

/-- Scan a raw parity list, charging one equality test on each full mask,
    the scaling of each matching coefficient and all running additions. -/
def collectAt (i : K) (a : Finset I) : Counted ℤ :=
  cisum (fun t => do
    let e ← cmaskEq io.items.length t.1 a
    if e then cscale t.2 (D i) else pure 0) (P.par i)

theorem collectAt_val (i : K) (a : Finset I) :
    (P.collectAt io D i a).val = P.mergedAt D i a := by
  rw [collectAt, cisum_val, List.map_congr_left (g := fun t => if t.1 = a then scale t.2 (D i) else 0)
    (fun t _ => by by_cases h : t.1 = a <;> simp [h]), sum_map_ite]
  rfl

def shiftAt (i : K) : Counted ℤ := do
  let z ← P.collectAt io D i ∅
  let v ← cscale (P.thr i) (D i)
  let s ← isubc z v
  isubc s (if P.strict i then 1 else 0)

theorem shiftAt_val (i : K) : (P.shiftAt io D i).val = P.constantAt D i := by
  simp only [shiftAt, bind_val, isubc_val, collectAt_val, cscale_val, constantAt]
  abel

def lookupAt (len : ℕ) (keys : P.Mk ko → Finset I) (i : K) (a : P.Mk ko) : Counted ℤ := do
  tick len
  P.collectAt io D i (keys a)

theorem lookupAt_val (len : ℕ) (i : K) (a : P.Mk ko) :
    (P.lookupAt io ko D len (P.mask ko) i a).val = P.coefAt ko D i a :=
  P.collectAt_val io D i (P.mask ko a)

variable [Fintype I] [Fintype K] [∀ i, Fintype (J i)] {q L : ℕ}

/-- Charge all input bits of the two supplied integer arrays. -/
def sourceSize (q : ℕ) := P.normSize q + Certified.certificateSize D U

structure PaidAt (q L : ℕ) : Prop where
  raw : P.normSize q ≤ L
  multiplier : ∀ i, scalarBits (D i : ℚ) ≤ L
  rangeBits : ∀ i, bitsAt U i + 1 ≤ L

theorem paidAt (h : P.sourceSize D U q ≤ L) : P.PaidAt D U q L := by
  unfold sourceSize at h
  refine ⟨by omega, fun i => ?_, fun i => ?_⟩
  · have := Certified.certificate_le D U i; omega
  · have := Certified.certificate_le D U i; unfold bitsAt; omega

variable {P D U} (h : P.PaidAt D U q L)
include h

theorem PaidAt.den (i : K) : D i ≤ 2^L := by
  have hh := num_le_of_bits (D i : ℚ)
  rw [Rat.num_natCast, Int.natAbs_natCast] at hh
  exact hh.trans (pow_le_pow_of (h.multiplier i))

abbrev mergePrice (n L : ℕ) := L * (n + 1 + 2 * opB L + opB (16 * L))

theorem PaidAt.merge (i : K) (a : Finset I) :
    (P.collectAt io D i a).cost ≤ mergePrice io.items.length L ∧
    (P.mergedAt D i a).natAbs ≤ L * 2^(2*L) := by
  let f : Finset I × ℚ → Counted ℤ := fun t => do
    let b ← cmaskEq io.items.length t.1 a
    if b then cscale t.2 (D i) else pure 0
  have term (t) (ht : t ∈ P.par i) : (f t).cost ≤ io.items.length + 1 + 2*opB L ∧
      (f t).val.natAbs ≤ 2^(2*L) := by
    by_cases e : t.1 = a
    · simpa [f,e] using And.intro (cscale_cost (P.nL_parsb h.raw i ht) (h.den i))
        (scale_le (P.nL_parsb h.raw i ht) (h.den i))
    · simp [f,e]
  have len := P.nL_par h.raw i
  have val := fun t ht => (term t ht).2
  refine ⟨(cisum_cost f _ (fun t ht => (term t ht).1) val (P.lenA_le h.raw _ len)).trans
    (Nat.mul_le_mul_right _ len), ?_⟩
  rw [← P.collectAt_val io D i a, collectAt, cisum_val]
  exact (isum_natAbs_le _ _ val).trans (Nat.mul_le_mul_right _ len)

theorem PaidAt.coefficients (i : K) (a : P.Mk ko) : (P.coefAt ko D i a).natAbs ≤ 2^(3*L) := by
  rw [show 3*L = L+2*L by omega, pow_add]
  unfold coefAt mergedAt
  refine (isum_natAbs_le _ _ fun t ht =>
    scale_le (P.nL_parsb h.raw i (List.mem_filter.mp ht).1) (h.den i)).trans ?_
  exact Nat.mul_le_mul_right _
    (((List.length_filter_le _ _).trans (P.nL_par h.raw i)).trans (le_two_pow_self _))

theorem PaidAt.shift (i : K) :
    (P.shiftAt io D i).cost ≤ mergePrice io.items.length L + 6 * opB (16*L) ∧
    (P.constantAt D i).natAbs ≤ 2^(3*L) := by
  let z := P.mergedAt D i ∅
  let v := scale (P.thr i) (D i)
  let s : ℤ := if P.strict i then 1 else 0
  obtain ⟨cost, val⟩ := h.merge io i ∅
  have vv : v.natAbs ≤ 2^(2*L) := scale_le (P.nL_thr h.raw i) (h.den i)
  have vc := cscale_cost (P.nL_thr h.raw i) (h.den i)
  have ss : s.natAbs ≤ 2^(2*L) := by unfold s; split <;> simp [Nat.one_le_two_pow]
  have big := Nat.mul_le_mul_right (2^(2*L)) (succ_le_two_pow L (P.nL_two h.raw))
  rw [Nat.add_mul, ← pow_add, show L+2*L=3*L by omega] at big
  have zz : z.natAbs ≤ L*2^(2*L) := val
  have sub := Int.natAbs_sub_le z v
  have fh {x : ℤ} (hx : x.natAbs ≤ 2^(3*L)) : Fits (x : ℚ) (16*L) :=
    Fits.int (hx.trans (pow_le_pow_of (by omega)))
  have c₁ := opCost_fits (fh (x:=z) (by omega)) (fh (x:=v) (by omega))
  have c₂ := opCost_fits (fh (x:=z-v) (by omega)) (fh (x:=s) (by omega))
  constructor
  · have hb : opB L ≤ opB (16*L) := opB_mono (by omega)
    simp only [shiftAt, bind_cost, isubc_cost, collectAt_val, cscale_val, isubc_val]
    exact (Nat.add_le_add cost (Nat.add_le_add vc (Nat.add_le_add c₁ c₂))).trans (by omega)
  · change (-v + z - s).natAbs ≤ _
    rw [add_comm, ← sub_eq_add_neg]
    exact (Int.natAbs_sub_le _ _).trans (by omega)

end ThresholdCounting.Mixed.MixedInput
