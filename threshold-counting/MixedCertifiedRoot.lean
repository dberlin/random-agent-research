module
public import MixedCertifiedRun

@[expose] public section
namespace ThresholdCounting.Mixed.MixedInput
open Counted Finset ParityScope ProductPanel
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K]
  {J : K → Type} [∀ i, Fintype (J i)] {d q L : ℕ} {P : MixedInput I K J d}
  (io : Order I) (ko : Order K) {D U : K → ℕ} (h : P.PaidAt D U q L)
include h

include io in
theorem PaidAt.value (i : K) (j : Option (J i)) (y : Bits I) :
    let v := P.cvalFrom D (P.constantAt D) i j y
    v.cost ≤ L + 4*opB (16*L) ∧ v.val.natAbs ≤ 2^(5*L) := by
  have k := P.nL_card_K h.raw
  cases j with
  | none =>
    refine ⟨?_, (h.shift io i).2.trans (pow_le_pow_of (by omega))⟩
    simp only [cvalFrom, bind_cost, tick_cost, pure_cost]; omega
  | some j =>
    let t := P.tab i j
    let a : ∀ _ : t.scope, Bool := fun v => y v
    have size : t.bits ≤ L := by have : 2*t.bits ≤ L := P.nL_tab h.raw i j; omega
    have w := (entry_bits_le t a).trans size
    have r := (rows_le_bits t).trans size
    have c := cscale_cost w (h.den i)
    have vv := scale_le w (h.den i)
    refine ⟨?_, vv.trans (pow_le_pow_of (by omega))⟩
    simp only [cvalFrom, bind_cost, tick_cost]
    have a₁ : opB L ≤ opB (16*L) := opB_mono (by omega)
    have a₂ : L ≤ opB (16*L) := by unfold opB; nlinarith
    exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add k r) w) c).trans (by omega)

variable [DecidableEq K] {ε : ℚ}

omit h [∀ i, Fintype (J i)] in
private theorem digit (b : K → ℕ) (u : Tests b ε) (i : K) :
    let S := ∑ i, b i
    let slotNo := slot u.1 ko.items (u.2.val : ℕ) i
    b i ≤ S ∧ slotNo ≤ 2^S ∧ (u.2.val : ℕ) ≤ 2^S := by
  have w := single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact ⟨w, (slot_bound u.1 ko.items _ i).le.trans
    ((width_bound _).trans (Nat.pow_le_pow_right (by decide) w)),
    u.2.val.isLt.le.trans (volume_bound u.1)⟩

include io in
theorem PaidAt.phase (u : Tests (bitsAt U) ε) (j : Σ i, Option (J i)) (y : Bits I) :
    let S := ∑ i, bitsAt U i
    let r := P.revalFrom ko ε D (P.constantAt D) (bitsAt U) u j y
    r.cost ≤ revalC ko.items.length S L ∧ Fits r.val (freqS S + 5*L) := by
  obtain ⟨i, a⟩ := j
  obtain ⟨w,slotBound,rank⟩ := digit ko _ u i
  obtain ⟨f,fc⟩ := cfreq_spec w (u.1 i) slotBound
  obtain ⟨c,v⟩ := h.value io i a y
  have cs := cslot_cost u.1 (fun j => (digit ko _ u j).1) ko.items _ rank i
  have cm := opCost_le' f (Fits.int v) (G:=freqS (∑ j, bitsAt U j)+5*L)
    (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  simp only [revalFrom, bind_cost, tick_cost, cmul_cost, bind_val, cmul_val, cslot_val]
  refine ⟨?_, f.mul (Fits.int v)⟩
  unfold revalC phaseReads
  omega

theorem PaidAt.rotations (u : Tests (bitsAt U) ε) :
    MBd (troot (P.testsAt ko D U ε) u) 1
      (1 + Fintype.card K * (freqS (∑ i, bitsAt U i) + 3*L + 1)) := by
  refine ⟨by simp [troot], fun a => ?_⟩
  have prod (i : K) (_ : i ∈ (univ : Finset K)) :
      Fits (rationalFreq (u.1 i) (slot u.1 ko.items (u.2.val : ℕ) i) * (P.coefAt ko D i a : ℚ))
        (freqS (∑ i, bitsAt U i) + 3*L) := by
    obtain ⟨w,s,_⟩ := digit ko _ u i
    have f := (cfreq_spec w (u.1 i) s).1
    rw [cfreq_val] at f
    exact f.mul (Fits.int (h.coefficients ko i a))
  have fit := Fits.two.mul (Fits.finset_sum _ _ prod)
  rw [card_univ] at fit
  exact fit

end ThresholdCounting.Mixed.MixedInput
