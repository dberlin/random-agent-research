module
public import MixedCertifiedEval
public import MixedFamilies

@[expose] public section
namespace ThresholdCounting.Mixed.MixedInput
open Counted Finset ParityScope ProductPanel
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
  {J : K → Type} [∀ i, Fintype (J i)] {d R : ℕ} (P : MixedInput I K J d)
  (io : Order I) (ko : Order K) (js : ∀ i, Order (J i)) (D U : K → ℕ) (O : MeanOracle R)
  {p : I → ℚ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (q : ℕ) {ε : ℚ} (he : 0 < ε)

omit [∀ i, Fintype (J i)] in
theorem runAt_val :
    (P.runWords ko O io js hp q he (P.expectedAt ko D U q)).val =
      ⟨termsAt io ko U he, (P.batchAt io ko js D U O hp q he).val.2⟩ := by
  simp only [runWords, packBatch_eq, batchAt, feed_val]
  rfl

omit [∀ i, Fintype (J i)] in
theorem runAt_cost : (P.prepareAt io ko D U q).cost +
    (P.runWords ko O io js hp q he (P.expectedAt ko D U q)).cost =
      (P.batchAt io ko js D U O hp q he).cost := by
  simp only [runWords, batchAt, feed_cost]

include he in
omit [DecidableEq K] in
theorem pinAt_size (s : Finset I) (x : Bits I) :
    P.baseAt D U (pinP p s x) (Families.tolerance I ε) q ≤ (P.baseAt D U p ε q)^10 := by
  let v := Fintype.card I
  let L := P.sizeAt D U p ε q
  have input : P.normSize q ≤ L := by unfold L sizeAt mixedSize; omega
  have n := P.nL_card_I input
  have two := P.nL_two input
  have h16 : Fits (16*((v:ℚ)+1)) (16*(v+1)) := by
    have := Fits.natSelf (16*(v+1)); push_cast at this; exact this
  have tol : scalarBits (Families.tolerance I ε) ≤ 2*(scalarBits ε+16*(v+1)+1) :=
    ((Fits.ofBits le_rfl).div h16).bits
  have sum : ∑ i, scalarBits (pinP p s x i) ≤ ∑ i, scalarBits (p i)+2*v := by
    refine (sum_le_sum (s:=univ) fun i _ => scalarBits_pinP p s x i).trans_eq ?_
    rw [sum_add_distrib]; simp [v,mul_comm]
  have size : P.sizeAt D U (pinP p s x) (Families.tolerance I ε) q ≤ 64*L := by
    have vv : v + 2 ≤ P.normSize q := by unfold v normSize; omega
    unfold L sizeAt mixedSize
    omega
  have count : ⌈1/Families.tolerance I ε⌉₊ ≤ 16*(v+1)*⌈1/ε⌉₊ := by
    rw [show Families.tolerance I ε = ε / (((16 : ℕ) : ℚ) * ((v+1 : ℕ) : ℚ)) by
      unfold Families.tolerance; push_cast; rfl]
    exact ceil_scaled_le (m:=16) (c:=v+1) (M:=v+1) le_rfl (by rw [← one_div]; exact Nat.le_ceil _) he
  unfold baseAt
  exact (Nat.add_le_add_right (Nat.add_le_add_left count _) _).trans
    (pin_size_arith (by unfold L at two; omega) (by unfold L; omega) n (by omega) (by omega) size)

omit [DecidableEq I] [DecidableEq K] [Fintype I] [∀ i, Fintype (J i)] in
theorem tally {L n : ℕ} (k : Fintype.card K ≤ L) (rows : List (K → Bool)) (len : rows.length = n)
    (o : K → Bool) :
    ((do
      let c ← csumN (fun a => do
        tick (Families.patternReads 0 (Fintype.card K))
        pure (if a = o then 1 else 0)) rows
      cdiv (c : ℚ) (n : ℚ)) : Counted ℚ).cost ≤ n*(Families.patternReads 0 L + opB n) + opB n := by
  let f : (K → Bool) → Counted ℕ := fun a => do
    tick (Families.patternReads 0 (Fintype.card K))
    pure (if a = o then 1 else 0)
  have hits : (rows.map fun a => (f a).val).sum ≤ n := (sum_ite_le_length o rows).trans len.le
  have cost := csumN_cost f rows (c:=Families.patternReads 0 L) (G:=n)
    (fun _ _ => by simpa only [f,bind_cost,tick_cost,pure_cost,Nat.add_zero] using
      Families.patternReads_le 0 k) (hits.trans (le_two_pow_self n))
  rw [len] at cost
  simp only [bind_cost,cdiv_cost]
  exact Nat.add_le_add cost (opCost_fits (Fits.natLe (by rw [csumN_val]; exact hits)) (Fits.natSelf n))

end ThresholdCounting.Mixed.MixedInput
