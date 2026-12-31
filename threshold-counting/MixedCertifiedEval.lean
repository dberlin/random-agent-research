module
public import MixedCertified
public import MixedClockEval

@[expose] public section
namespace ThresholdCounting.Mixed.MixedInput
open Counted Finset ParityScope ProductPanel
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
  {J : K → Type} [∀ i, Fintype (J i)] {d q L : ℕ}
  (P : MixedInput I K J d) (io : Order I) (ko : Order K) (js : ∀ i, Order (J i)) (D U : K → ℕ)

omit [DecidableEq K] in
theorem readScoreAt (i : K) (x : Bits I) :
    (P.cSFrom ko js (P.expectedAt ko D U q) i x).val = P.totalAt ko D x i := by
  have tab (j : Option (J i)) :
      (P.cvalFrom D (P.constantAt D) i j x).val = (P.scoreAt D i j).value x := by
    cases j <;> rfl
  simp only [cSFrom, expectedAt, bind_val, cisum_val, iaddc_val, tab, cchiZ, pure_val,
    imulc_val, Order.sum_eq']
  rfl

theorem readAnswersAt (hd : P.ClearsAt D) (x : Bits I) :
    (P.cansFrom ko js (P.expectedAt ko D U q) x).val = P.answer x := by
  rw [← P.answersAt ko D hd x, cansFrom, Families.cfillD_val _ _ ko]
  funext i
  simp only [bind_val, pure_val, readScoreAt]
  rfl

private lemma accumulated {α : Type} (l : List α) (g : α → Counted ℤ) {c m : ℕ}
    (size : 2 ≤ L) (len : l.length ≤ m) (small : m ≤ L+1)
    (item : ∀ x, (g x).cost ≤ c ∧ (g x).val.natAbs ≤ 2^(5*L)) :
    (cisum g l).cost ≤ m*(c+opB (16*L)) ∧ (cisum g l).val.natAbs ≤ 2^(16*L) := by
  have h : (l.length+1)*2^(5*L) ≤ 2^(16*L) := by
    refine (Nat.mul_le_mul_right _ (show l.length+1 ≤ 2^L by
      have := succ_le_two_pow L size; omega)).trans ?_
    rw [← pow_add]; exact pow_le_pow_of (by omega)
  refine ⟨(cisum_cost g l (fun x _ => (item x).1) (fun x _ => (item x).2) h).trans
    (Nat.mul_le_mul_right _ len), ?_⟩
  rw [cisum_val]
  exact (isum_natAbs_le _ _ fun x _ => (item x).2).trans
    ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans h)

variable {P D U} (h : P.PaidAt D U q L)
include h io

omit [DecidableEq K] in
theorem PaidAt.scoreCost (i : K) (x : Bits I) :
    (P.cSFrom ko js (P.expectedAt ko D U q) i x).cost ≤
      (L+1)*(L+4*opB (16*L)+opB (16*L)) + L*((L+1)+opB (16*L)+opB (16*L)) + opB (16*L) := by
  let mo := maskOrder (P.maskList ko).length
  let rot : P.Mk ko → Counted ℤ := fun a => do
    let c ← cchiZ (Fintype.card I) (P.mask ko a) x
    imulc (P.coefAt ko D i a) c
  have m : mo.items.length ≤ L := by rw [Order.length,Fintype.card_fin]; exact P.nL_masks ko h.raw
  have jn : (optOrder (js i)).items.length ≤ L+1 := by
    simp only [optOrder,List.length_cons,List.length_map]
    exact Nat.add_le_add_right ((js i).unique.length_le_card.trans (P.nL_J h.raw i)) _
  obtain ⟨ct,vt⟩ := accumulated (optOrder (js i)).items (fun j => P.cvalFrom D (P.constantAt D) i j x)
    (P.nL_two h.raw) jn le_rfl (fun j => h.value io i j x)
  have step (a) : (rot a).cost ≤ L+1+opB (16*L) ∧ (rot a).val.natAbs ≤ 2^(5*L) := by
    have sign : (chi (P.mask ko a) x).natAbs = 1 := by
      rcases chi_sign (P.mask ko a) x with e|e <;> simp [e]
    have v := h.coefficients ko i a
    simp only [rot, cchiZ, bind_cost, bind_val, tick_cost, pure_cost, pure_val, Nat.add_zero,
      imulc_val, imulc_cost, Int.natAbs_mul, sign, mul_one]
    exact ⟨Nat.add_le_add (Nat.add_le_add_right (P.nL_card_I h.raw) _)
      (opCost_fits (Fits.int (v.trans (pow_le_pow_of (by omega))))
        (Fits.int (by rw [sign]; exact Nat.one_le_two_pow))), v.trans (pow_le_pow_of (by omega))⟩
  obtain ⟨cr,vr⟩ := accumulated mo.items rot (P.nL_two h.raw) m (Nat.le_succ L) step
  simp only [cSFrom, expectedAt, bind_cost, iaddc_cost]
  refine (Nat.add_le_add ct (Nat.add_le_add cr (opCost_fits (Fits.int vt) (Fits.int vr)))).trans_eq ?_
  exact (Nat.add_assoc _ _ _).symm

/-- Reuse the stored mixed evaluator. The final sign test uses the
    certificate; the two internal accumulations do not. -/
theorem PaidAt.answersCost (hu : P.RangeAt ko D U) (x : Bits I) :
    (P.cansFrom ko js (P.expectedAt ko D U q) x).cost ≤ cansB L := by
  have k := P.nL_card_K h.raw
  have n := P.nL_card_I h.raw
  have m : (P.expectedAt ko D U q).order.items.length ≤ L := by
    rw [Order.length,Fintype.card_fin]; exact P.nL_masks ko h.raw
  unfold cansFrom cansB
  refine (Families.cfillD_cost _ _ _ ?_).trans
    (Nat.mul_le_mul_right _ (ko.unique.length_le_card.trans k))
  intro i
  have len : Nat.log 2 (U i)+1 ≤ L := h.rangeBits i
  have fit := (hu x i).trans ((Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le.trans
    (pow_le_pow_of (by omega : Nat.log 2 (U i)+1 ≤ 16*L)))
  simp only [bind_cost, tick_cost, pure_cost, Nat.add_zero, readScoreAt]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    (Nat.add_le_add (h.scoreCost io ko js i x) (opCost_fits (Fits.int fit) Fits.zero))

end ThresholdCounting.Mixed.MixedInput
