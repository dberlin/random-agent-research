module

public import CertifiedTables

@[expose] public section
namespace ThresholdCounting.Certified.Automatic
open Finset ProductPanel Counted

/-- The integer magnitude of the normalized product. Compatibility of D
is needed only when interpreting this value as the cleared score. -/
def magnitude (D : ℕ) (q : ℚ) := ((D : ℚ) * q).num.natAbs

def readMagnitude (addr D : ℕ) (q : ℚ) : Counted ℕ := do
  tick (addr + scalarBits (D : ℚ) + scalarBits q)
  let y ← cmul D q
  tick (scalarBits y)
  pure y.num.natAbs

lemma readMagnitude_val (addr D : ℕ) (q : ℚ) :
    (readMagnitude addr D q).val = magnitude D q := rfl

abbrev entryPrice (L : ℕ) := L * L + (L * L + 1) + L + L + (4*L+5)^2 + 2*(L+L+1)

lemma magnitude_le {L D : ℕ} {q : ℚ} (hd : scalarBits (D : ℚ) ≤ L) (hq : scalarBits q ≤ L) :
    magnitude D q ≤ 2^(L+L) := ((Fits.ofBits hd).mul (Fits.ofBits hq)).reduced.1

lemma readMagnitude_cost {L D addr : ℕ} {q : ℚ} (hd : scalarBits (D : ℚ) ≤ L)
    (hq : scalarBits q ≤ L) (ha : addr ≤ L * L + (L * L + 1)) :
    (readMagnitude addr D q).cost ≤ entryPrice L := by
  have bits := ((Fits.ofBits hd).mul (Fits.ofBits hq)).bits
  have op := opCost_le' (Fits.ofBits hd) (Fits.ofBits hq) le_rfl le_rfl
  simp only [readMagnitude,entryPrice,bind_cost,tick_cost,cmul_cost,cmul_val,pure_cost]
  omega

variable {I : Type} {A : I → Type} {d : ℕ} [DecidableEq I] [∀ i, Fintype (A i)]

/-- Exactly the maximum over the literal table, including scope zero. -/
def localMax (t : RationalTable A d) (D : ℕ) := univ.sup fun r => magnitude D (t.entry r)

lemma localMax_le (t : RationalTable A d) {L D : ℕ} (hd : scalarBits (D : ℚ) ≤ L)
    (ht : t.bits ≤ L) : localMax t D ≤ 2^(L+L) :=
  Finset.sup_le fun r _ => magnitude_le hd ((entry_bits_le t r).trans ht)

variable (letters : ∀ i, Roster (A i)) (io : Order I)

def scanMax (t : RationalTable A d) (D : ℕ) : Counted ℕ := do
  let rows ← crowList io.items.length letters io t.scope
  tick (2 * rows.length)
  cmaxM (fun r => readMagnitude (wordAddr letters io t.scope) D (t.entry r)) rows

lemma scanMax_val [∀ i, DecidableEq (A i)] (t : RationalTable A d) (D : ℕ) :
    (scanMax letters io t D).val = localMax t D := by
  simp only [scanMax,bind_val,crowList_val,cmaxM_val,readMagnitude_val]
  rw [foldr_max_eq_sup,(rowOrder letters io t.scope).toFinset_eq]
  rfl

abbrev scanPrice (L : ℕ) := L*(L+2) + (L+1)*(L*(L+6)) + L*(L+2) +
    (2*L + L*(entryPrice L + opB (L+L)))

lemma scanMax_cost [Fintype I] (t : RationalTable A d) {L D : ℕ}
    (hd : scalarBits (D : ℚ) ≤ L) (ht : t.bits ≤ L)
    (hi : Fintype.card I ≤ L) (ha : ∀ i, (letters i).items.length ≤ L) :
    (scanMax letters io t D).cost ≤ scanPrice L := by
  classical
  let R := (rowOrder letters io t.scope).items
  have length : R.length ≤ L := ((rowOrder letters io t.scope).length).le.trans
    ((rows_le_bits t).trans ht)
  have hn := io.length.le.trans hi
  have hs := (card_le_univ t.scope).trans hi
  have addr := (wordAddr_le ha io t.scope).trans
    (Nat.add_le_add (Nat.mul_le_mul hi hi) (Nat.add_le_add_right (Nat.mul_le_mul_right _ hi) 1))
  simp only [scanMax,bind_cost,crowList_val,tick_cost]
  apply Nat.add_le_add
  · refine (crowList_cost io.items.length letters io t.scope).trans ?_
    change io.items.length * (t.scope.card+2) + (io.items.length+1)*(R.length*(io.items.length+6)) +
      R.length*(t.scope.card+2) ≤ _
    gcongr
  · refine Nat.add_le_add (Nat.mul_le_mul_left _ length) ?_
    refine (cmaxM_cost _ R (c:=entryPrice L) (G:=L+L) (fun r _ => ?_)
      (fun r _ => ?_)).trans (Nat.mul_le_mul_right _ length)
    · exact readMagnitude_cost hd ((entry_bits_le t r).trans ht) addr
    · exact magnitude_le hd ((entry_bits_le t r).trans ht)

end ThresholdCounting.Certified.Automatic
