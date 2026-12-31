module
public import MixedCertifiedFlags

@[expose] public section
namespace ThresholdCounting.Mixed.MixedInput
open Counted Finset ParityScope ProductPanel Families
variable {I K : Type} [DecidableEq I] [Fintype K] [DecidableEq K] {J : K → Type} {d : ℕ}
  (P : MixedInput I K J d) (io : Order I) (ko : Order K) (D U : K → ℕ)

def expectedAt (q : ℕ) : Prepared I K (P.Mk ko) :=
  ⟨maskOrder (P.maskList ko).length, D, P.constantAt D, P.mask ko, P.coefAt ko D,
    bitsAt U, fun a => decide (a ∈ P.exemptAt ko D U q)⟩

/-- For each of k comparisons, two input array reads, one scale read
    for the constant, and one for each of the m merged coefficients
    (retain that scalar during its parity scan). Each of the m exemption
    tests in this row reads its width and both levels of the coefficient
    bank: k + k + m. Two more k-step traversals reserve the width array
    projections for the roster and precision. Thus per row we pay for
    (5 + m)k + m(2k + m) visits plus loop overhead. Mask-list reads
    themselves are charged separately by `lookupAt`. -/
def storedReads (k m : ℕ) := k * (8*(k+m+1)^2)

theorem storedReads_cover (k m : ℕ) :
    k*((5+m)*k + m*(2*k+m)) ≤ storedReads k m := by
  apply Nat.mul_le_mul_left
  nlinarith

/-- Read the certificate once and pass the computed widths and merged
    coefficients, rather than width or exemption advice, to the solver. -/
def prepareAt (q : ℕ) : Counted (Prepared I K (P.Mk ko)) := do
  let a ← cfillD (Q := fun _ => ℕ × ℕ) (readAt D U) (fun _ => (1,0)) ko.items
  let den := fun i => (a i).1
  let b := fun i => (a i).2
  let ct ← cfillD (Q := fun _ => ℤ) (P.shiftAt io den) (fun _ => 0) ko.items
  let m ← P.indexedMasks io ko
  tick (storedReads ko.items.length m.1.length)
  let keys := P.keysOf ko m.1
  let cf ← cfillD (Q := fun _ => P.Mk ko → ℤ) (fun i =>
    cfillD (Q := fun _ => ℤ) (P.lookupAt io ko den m.1.length keys i) (fun _ => 0) m.2.items)
    (fun _ _ => 0) ko.items
  let ex ← cfillD (Q := fun _ => Bool) (P.cexemptFrom ko b cf q) (fun _ => false) m.2.items
  pure ⟨m.2,den,ct,keys,cf,b,ex⟩

theorem prepareAt_val (q : ℕ) : (P.prepareAt io ko D U q).val = P.expectedAt ko D U q := by
  simp only [prepareAt, bind_val, pure_val, cfillD_val, readAt_val, shiftAt_val,
    indexedMasks_val, keysOf_val, lookupAt_val, flagAt_val]
  rfl

variable [Fintype I] [∀ i, Fintype (J i)] {P D U} {q L : ℕ} (h : P.PaidAt D U q L)
include h

theorem PaidAt.preparation : (P.prepareAt io ko D U q).cost ≤ prepB io.items.length L := by
  have n := ko.unique.length_le_card.trans (P.nL_card_K h.raw)
  let mo := maskOrder (P.maskList ko).length
  have m : mo.items.length ≤ L := by
    rw [Order.length,Fintype.card_fin]; exact P.nL_masks ko h.raw
  have first := (cfillD_cost (Q := fun _ => ℕ × ℕ) (readAt D U) (fun _ => (1,0)) ko.items
    h.read).trans (Nat.mul_le_mul_right _ n)
  have ct := (cfillD_cost (Q := fun _ => ℤ) (P.shiftAt io D) (fun _ => 0) ko.items
    (fun i => (h.shift io i).1)).trans (Nat.mul_le_mul_right _ n)
  have maskCost : (P.indexedMasks io ko).cost ≤ L*(1+4*L)+L*(io.items.length+1+2)+
      L*(L*(io.items.length+1+1)+2)+(L+L) := by
    simp only [indexedMasks, cmasks_val]
    have len := P.nL_masks ko h.raw
    exact Nat.add_le_add (P.cmasks_cost io ko h.raw) (Nat.add_le_add len len)
  let lookup := P.lookupAt io ko D (P.maskList ko).length (P.mask ko)
  have entry (i a) : (lookup i a).cost ≤ L + mergePrice io.items.length L :=
    Nat.add_le_add (P.nL_masks ko h.raw) (h.merge io i (P.mask ko a)).1
  have cf := (cfillD_cost (Q := fun _ => P.Mk ko → ℤ) (fun i =>
    cfillD (Q := fun _ => ℤ) (lookup i) (fun _ => 0) mo.items) (fun _ _ => 0) ko.items
    (fun i => (cfillD_cost _ _ _ (entry i)).trans (Nat.mul_le_mul_right _ m))).trans
      (Nat.mul_le_mul_right _ n)
  have flags := (cfillD_cost (Q := fun _ => Bool) (P.cexemptFrom ko (bitsAt U) (P.coefAt ko D) q)
    (fun _ => false) mo.items (h.flag ko)).trans (Nat.mul_le_mul_right _ m)
  have visits : storedReads ko.items.length (P.maskList ko).length ≤
      L * ((L * (ProductPanel.tabB io.items.length 2 L + 1) + (2 * L + 2) * opB (16 * L)) + 1) := by
    unfold storedReads
    refine Nat.mul_le_mul n ?_
    have len := P.nL_masks ko h.raw
    have r := Nat.pow_le_pow_left (show ko.items.length + (P.maskList ko).length + 1 ≤
      L + L + 1 by omega) 2
    have t : 8*(L+L+1)^2 ≤ opB (16*L) := by unfold opB; nlinarith
    have u : opB (16*L) ≤ (2*L+2)*opB (16*L) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  simp only [prepareAt, bind_cost, tick_cost, pure_cost, cfillD_val, readAt_val, indexedMasks_val,
    keysOf_val, lookupAt_val, Nat.add_zero]
  refine (Nat.add_le_add first (Nat.add_le_add ct (Nat.add_le_add maskCost
    (Nat.add_le_add visits (Nat.add_le_add cf flags))))).trans ?_
  unfold prepB mergePrice flagPrice
  have reserve : 2*L + L*(3*opB (16*L)) ≤ L*(3*opB (16*L)) + opB (16*L) +
      L*(2*opB (16*L)) + 2*opB (16*L) + (5*L+1)*(3*opB (16*L)) := by
    have : 2*L ≤ opB (16*L) := by unfold opB; nlinarith
    omega
  have := Nat.mul_le_mul_left L (Nat.add_le_add_right reserve 1)
  omega

end ThresholdCounting.Mixed.MixedInput
