module
public import MixedCertifiedDoubleSize

@[expose] public section
namespace ThresholdCounting.Mixed.CertifiedDouble
open Finset Sketch MixedInput ProductPanel Counted

private lemma hits_cost {m X : ℕ} (big : 2 ≤ X) (len : m ≤ X^13300)
    (rows : List (Slot → Bool)) (count : rows.length = m) (e : (Slot → Bool) → Bool) :
    (hits e rows).cost ≤ X^39910 ∧ Fits ((hits e rows).val : ℚ) (X^13300) := by
  have le := (indicator_sum_le rows e).trans (count.le.trans len)
  refine ⟨?_, Fits.natLe (by simp only [hits,csumN_val,bind_val,pure_val]; exact le)⟩
  have cost := csumN_cost (fun a => do tick 32; pure (if e a then 1 else 0)) rows
    (c:=32) (G:=X^13300) (fun _ _ => by simp) (le.trans Nat.lt_two_pow_self.le)
  rw [count] at cost
  exact cost.trans (pw_mono big (pw_mul len (eventReads_le big (Nat.zero_le _)))
    (by decide : 13300+26610 ≤ 39910))

private lemma diff_cost {m X : ℕ} (big : 2 ≤ X) (len : m ≤ X^13300)
    (rows : List (Slot → Bool)) (count : rows.length = m) :
    (diff m rows).cost ≤ X^39910+(X^39910+(X^26608+(X^26608+(X^26610+X^26610)))) ∧
    Fits (diff m rows).val (X^13303) := by
  obtain ⟨cp,fp⟩ := hits_cost big len rows count plusEvent
  obtain ⟨cm,fm⟩ := hits_cost big len rows count minusEvent
  have f := Fits.natLe len
  have widen := pw_mono big (pw_add big (le_refl (X^13300)) (le_refl (X^13300)))
    (by decide : max 13300 13300 + 1 ≤ 13301)
  have a := (fp.div f).mono widen
  have b := (fm.div f).mono widen
  have div := pw_mono big (opB_le_pow big (le_refl (X^13300))) (by decide : 2*13300+8 ≤ 26608)
  have add := pw_mono big (opB_le_pow big (le_refl (X^13301))) (by decide : 2*13301+8 ≤ 26610)
  simp only [diff,bind_cost,cadd_cost,cdiv_cost,cneg_cost,bind_val,cdiv_val,cneg_val,cadd_val]
  refine ⟨Nat.add_le_add cp (Nat.add_le_add cm (Nat.add_le_add ((opCost_fits fp f).trans div)
    (Nat.add_le_add ((opCost_fits fm f).trans div) (Nat.add_le_add ((opCost_fits b Fits.zero).trans add)
      ((opCost_fits a b.neg).trans add))))), (a.add b.neg).mono ?_⟩
  exact pw_mono big (pw_add big (pw_add big (le_refl (X^13301)) (le_refl (X^13301)))
    (show 1 ≤ X^0 by simp)) (by decide : max (max 13301 13301 + 1) 0 + 1 ≤ 13303)

variable {n d R : ℕ} {J : Type} [Fintype J]
  (P : MixedInput (Fin n) Unit (fun _ => J) d) (D U : Unit → ℕ) (O : MeanOracle (2*R))
  (q : ℕ) (jo : Order J) {τ : ℚ} (ht : 0 < τ)

private theorem measure_cost (B : MixedInput (Pair n) Slot (dJ J n) (max 1 d))
    (w : ℕ) {ε : ℚ} (he : 0 < ε) (one : ε ≤ 1) (hu : B.RangeAt dOrder (lift D 1) (lift U w))
    (hr : B.ReadAt dOrder (lift D 1) (lift U w) q (2*R)) {X : ℕ} (big : 2 ≤ X)
    (size : B.baseAt (lift D 1) (lift U w) (fun _ => 1/2) ε q ≤ X^50) :
    let result := measure D U O q jo B w he
    result.cost ≤ X^sliceExpo O d q + (X^26600 + (X^14801 +
      (X^39910+(X^39910+(X^26608+(X^26608+(X^26610+X^26610))))))) ∧
    Fits result.val (X^13303) := by
  let io := dIO n
  let mul := lift D 1
  let lim := lift U w
  let z := B.expectedAt dOrder mul lim q
  let ans := B.cansFrom dOrder (dJS jo) z
  let m := termsAt io dOrder lim he
  let out := B.batchAt io dOrder (dJS jo) mul lim O (half_bounds (I:=Pair n)) q he
  let rows := cmapM (fun i => ans (out.val.2 i)) (List.finRange m)
  obtain ⟨cost,nwords⟩ := B.batchAt_cost io dOrder (dJS jo) mul lim O
    (half_bounds (I:=Pair n)) q he hr one
  have paid : B.PaidAt mul lim q (X^50) := B.paidAt _ _
    (le_trans (by unfold sourceSize baseAt sizeAt mixedSize mul lim; omega) size)
  have length : m ≤ X^13300 := liftPower nwords size (by decide)
  have clock : out.cost ≤ X^sliceExpo O d q := by
    refine cost.trans ((Nat.pow_le_pow_left size _).trans_eq ?_)
    rw [← pow_mul,sliceExpo,Nat.mul_assoc 50]
  have each (i) : (ans (out.val.2 i)).cost ≤ X^1500 := by
    have y := paid.answersCost io dOrder (dJS jo) hu (out.val.2 i)
    have cost₁ := y.trans (cansB_le (pw_mono big (show 2 ≤ X^1 by simpa using big)
      (by decide : 1 ≤ 50)) le_rfl)
    exact liftPower cost₁ (le_refl (X^50)) (by decide)
  have eval : rows.cost ≤ X^14801 := by
    have fee := cmapM_cost (fun i => ans (out.val.2 i)) (List.finRange m) (fun i _ => each i)
    rw [List.length_finRange] at fee
    exact fee.trans (pw_mono big (pw_mul length (pw_add big (le_refl (X^1500)) (show 1 ≤ X^0 by simp)))
      (by decide : 13300+(max 1500 0+1) ≤ 14801))
  obtain ⟨fee,fit⟩ := diff_cost big length rows.val (by simp [rows])
  simp only [measure,runMeasure,bind_cost,bind_val,prepareAt_val,tick_cost]
  rw [runAt_val]
  rw [← Nat.add_assoc,runAt_cost]
  have reads := pw_mono big (pw_mul length length) (by decide : 13300+13300 ≤ 26600)
  exact ⟨Nat.add_le_add clock (Nat.add_le_add reads (Nat.add_le_add eval fee)),fit⟩

theorem expo_pos : 1 ≤ sliceExpo O d q := by
  unfold sliceExpo
  exact Nat.mul_pos (by unfold mixedExpo; omega) Nat.one_le_two_pow

theorem slice_cost (hd : P.ClearsAt D) (hu : P.RangeAt ordUnit D U)
    (hr : P.ReadAt ordUnit D U q R) (one : τ ≤ 1) (j : ℕ) (u : Fin n → Bool) (l : ℕ)
    (hj : j ≤ n) (hl : l ≤ 2*j) :
    let X := base P D U q τ ^ 2
    (slice P D U O q jo ht j u l).cost ≤ X^(sliceExpo O d q + 50000) ∧
    Fits (slice P D U O q jo ht j u l).val (X^13303) := by
  intro X
  have big : 2 ≤ X := (base_le P D U q τ).1.trans (Nat.le_self_pow (by decide) _)
  have sz := size_bound P D U q ht j u l hj (by omega)
  have start : doubleReads (P.sourceSize D U q) n + (sliceNumbers τ j l).cost +
      (weightBound j l).cost ≤ X^64 := setup_bound P D U q τ j l hj (by omega)
  obtain ⟨run,fit⟩ := measure_cost (X := X) D U O q jo (double P j u l) (2*j+l+1) (tol_pos ht j)
    (tol_le_one ht one j) (range P D U j u l hd hu) (read P D U j u l hr) big sz
  rw [slice_eq]
  have total := slice_arith (X := X) (A := sliceExpo O d q) big (expo_pos O q)
  exact ⟨(Nat.add_le_add start run).trans total,fit⟩

end ThresholdCounting.Mixed.CertifiedDouble
