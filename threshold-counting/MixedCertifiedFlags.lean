module
public import MixedCertifiedMerge

@[expose] public section
namespace ThresholdCounting.Mixed.MixedInput
open Counted Finset ParityScope ProductPanel
variable {I K : Type} [DecidableEq I] {J : K → Type} {d : ℕ}
  (P : MixedInput I K J d) (ko : Order K) (D U : K → ℕ)

/-- Read D and U and determine the width by halving the supplied U,
    before deciding exemption. This pass has no access to partial sums. -/
def readAt (i : K) : Counted (ℕ × ℕ) := do
  tick (scalarBits (D i : ℚ) + (Nat.log 2 (U i) + 1))
  let b ← clog2 (U i) (U i)
  pure (D i,b)

theorem readAt_val (i : K) : (readAt D U i).val = (D i,bitsAt U i) := by
  simp only [readAt, bind_val, pure_val, clog2_val _ _ le_rfl]; rfl

variable [Fintype K]

omit [Fintype K] in
theorem testAt_val (q : ℕ) (a : P.Mk ko) (i : K) :
    (P.cexTestFrom ko (bitsAt U) (P.coefAt ko D) q a i).val =
      decide (((2:ℚ)^q * (2 * (P.coefAt ko D i a : ℚ) / (2 * half (bitsAt U i)))).den = 1) := by
  simp only [cexTestFrom, bind_val, cpow2_val, nminc_val, cmul_val, cdiv_val, tick, pure_val]
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  rw [← exempt_den_iff (P.coefAt ko D i a) (bitsAt U i) q]
  push_cast
  rw [show ((2 : ℚ) ^ (bitsAt U i + 1)) = (half (bitsAt U i) : ℚ) by
    unfold half; push_cast; ring]
  exact decide_eq_true_iff

theorem flagAt_val (q : ℕ) (a : P.Mk ko) :
    (P.cexemptFrom ko (bitsAt U) (P.coefAt ko D) q a).val = decide (a ∈ P.exemptAt ko D U q) := by
  simp only [cexemptFrom, bind_val, cmapM_val, tick, pure_val, testAt_val, exemptAt, mem_filter,
    mem_univ, true_and]
  rw [Bool.eq_iff_iff]
  simp only [List.all_map, List.all_eq_true, Function.comp, id, decide_eq_true_eq]
  exact ⟨fun h i => h i (ko.all i), fun h i _ => h i⟩

abbrev flagPrice (L : ℕ) := 2 * ((5*L+1)*opB (16*L)) + 5*opB (16*L) + (26*L+10)

variable [Fintype I] [∀ i, Fintype (J i)] {P D U} {q L : ℕ} (h : P.PaidAt D U q L)
include h

theorem PaidAt.read (i : K) : (readAt D U i).cost ≤ 2*L + L*(3*opB (16*L)) := by
  have w : Nat.log 2 (U i)+1 ≤ L := h.rangeBits i
  have bd : U i ≤ 2^(16*L) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le.trans
    (pow_le_pow_of (by omega))
  simp only [readAt, bind_cost, tick_cost, pure_cost, Nat.add_zero]
  exact Nat.add_le_add (by have := h.multiplier i; omega)
    ((clog2_cost _ _ bd).trans (Nat.mul_le_mul_right _ w))

theorem PaidAt.test (a : P.Mk ko) (i : K) :
    (P.cexTestFrom ko (bitsAt U) (P.coefAt ko D) q a i).cost ≤ flagPrice L := by
  let w := bitsAt U i
  have hw : w+1 ≤ L := h.rangeBits i
  have hm : min q (w+1) ≤ w+1 := min_le_right _ _
  have pow (s : ℕ) (hs : s ≤ L) : (cpow2 s).cost ≤ (5*L+1)*opB (16*L) :=
    (cpow2_cost s).trans (Nat.mul_le_mul (by omega) (opB_mono (by omega)))
  have p₁ := pow (w+1) hw
  have p₂ := pow _ (hm.trans hw)
  have cmp : opCost (q : ℚ) ((w+1 : ℕ) : ℚ) ≤ opB (16*L) :=
    opCost_nat ((P.nL_q h.raw).trans (pow_le_pow_of (by omega)))
      ((le_two_pow_self _).trans (pow_le_pow_of (by omega)))
  have fc := Fits.int (h.coefficients ko i a)
  have fh : Fits ((2 ^ (w+1) : ℕ) : ℚ) (w+1) := Fits.nat le_rfl
  have ft : Fits ((2 ^ min q (w+1) : ℕ) : ℚ) (w+1) := Fits.nat (pow_le_pow_of hm)
  have fa := Fits.two.mul fc
  have fd := Fits.two.mul fh
  have fu := fa.div fd
  have c₁ := opCost_le' Fits.two fc (G:=16*L) (by omega) (by omega)
  have c₂ := opCost_le' Fits.two fh (G:=16*L) (by omega) (by omega)
  have c₃ := opCost_le' fa fd (G:=16*L) (by omega) (by omega)
  have c₄ := opCost_le' ft fu (G:=16*L) (by omega) (by omega)
  have last := (ft.mul fu).bits
  simp only [cexTestFrom, bind_cost, tick_cost, pure_cost, nminc_cost, cmul_cost, cdiv_cost,
    cpow2_val, nminc_val, cmul_val, cdiv_val]
  change (cpow2 (w+1)).cost + _ ≤ _
  unfold flagPrice
  have width : opB (16*L) = (4*(16*L)+5)^2 := rfl
  unfold w at *
  omega

theorem PaidAt.flag (a : P.Mk ko) :
    (P.cexemptFrom ko (bitsAt U) (P.coefAt ko D) q a).cost ≤ L*(flagPrice L+1)+L := by
  have n := ko.unique.length_le_card.trans (P.nL_card_K h.raw)
  simp only [cexemptFrom, bind_cost, tick_cost, pure_cost, cmapM_val, List.length_map, Nat.add_zero]
  exact Nat.add_le_add ((cmapM_cost _ _ (fun i _ => h.test ko a i)).trans (Nat.mul_le_mul_right _ n)) n

end ThresholdCounting.Mixed.MixedInput
