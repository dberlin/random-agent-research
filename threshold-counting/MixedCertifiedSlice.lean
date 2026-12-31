module
public import MixedCertifiedPin
public import MixedCertifiedRead
public import MixedSketchClock

@[expose] public section
namespace ThresholdCounting.Mixed.CertifiedDouble
open Finset Sketch MixedInput ProductPanel Counted
variable {n d R : ℕ} {J : Type} [Fintype J]
  (P : MixedInput (Fin n) Unit (fun _ => J) d) (D U : Unit → ℕ) (O : MeanOracle (2*R))
  (q : ℕ) (jo : Order J) {τ : ℚ} (ht : 0 < τ) (j : ℕ) (u : Fin n → Bool) (l : ℕ)

def hits (e : (Slot → Bool) → Bool) (rows : List (Slot → Bool)) :=
  csumN (fun a => do tick 32; pure (if e a then 1 else 0)) rows

def diff (m : ℕ) (rows : List (Slot → Bool)) : Counted ℚ := do
  let p ← hits plusEvent rows
  let r ← hits minusEvent rows
  let a ← cdiv (p : ℚ) (m : ℚ)
  let b ← cdiv (r : ℚ) (m : ℚ)
  let c ← cneg b
  cadd a c

private theorem hit_eq {m : ℕ} (f : Fin m → Slot → Bool) (e : (Slot → Bool) → Bool) :
    (hits e ((List.finRange m).map f)).val = (univ.filter fun i => e (f i)).card := by
  simp only [hits,csumN_val,bind_val,pure_val,List.map_map,Function.comp_def]
  rw [sum_finRange, ← sum_filter,sum_const,smul_eq_mul,mul_one]

/-- One physical preparation, used both in list selection and in reading
    out the event frequencies. The expression 2j+l+1 is also computed. -/
def weightBound (j l : ℕ) : Counted ℕ := do
  let a ← nmulc 2 j
  let b ← naddc a l
  naddc b 1

theorem weightBound_val : (weightBound j l).val = 2*j+l+1 := rfl

def runMeasure {I Z : Type} (prep : Counted Z)
    (run : Z → Counted (Σ k : ℕ, Fin k → I → Bool))
    (read : Z → (I → Bool) → Counted (Slot → Bool)) : Counted ℚ := do
  let z ← prep
  let a ← run z
  tick (a.1*a.1)
  let rows ← cmapM (fun i => read z (a.2 i)) (List.finRange a.1)
  diff a.1 rows

noncomputable def measure (B : MixedInput (Pair n) Slot (dJ J n) (max 1 d))
    (w : ℕ) {ε : ℚ} (he : 0 < ε) : Counted ℚ :=
  runMeasure (I := Pair n) (B.prepareAt (dIO n) dOrder (lift D 1) (lift U w) q)
    (B.runWords dOrder O (dIO n) (dJS jo) (half_bounds (I:=Pair n)) q he)
    (B.cansFrom dOrder (dJS jo))

noncomputable def slice : Counted ℚ :=
  withSlice ht (P.thr ()) (P.sourceSize D U q) n j l fun _ he a _ => do
    let w ← weightBound j l
    measure D U O q jo (sliceInput P j u l a) w he

private theorem diff_val {I : Type} {m : ℕ} (f : (I → Bool) → Slot → Bool) (ys : Fin m → I → Bool) :
    (diff m ((List.finRange m).map fun i => f (ys i))).val =
      eventFrequency ys (plusEvent ∘ f) - eventFrequency ys (minusEvent ∘ f) := by
  rw [eventFrequency_card,eventFrequency_card]
  simp only [diff,bind_val,hit_eq,cdiv_val,cneg_val,cadd_val,Function.comp_apply,sub_eq_add_neg]

private theorem pipeline {I Z : Type} {m : ℕ} (prep : Counted Z)
    (run : Z → Counted (Σ k : ℕ, Fin k → I → Bool))
    (read : Z → (I → Bool) → Counted (Slot → Bool))
    (expected : Z) (ys : Fin m → I → Bool) (f : (I → Bool) → Slot → Bool)
    (hprep : prep.val = expected) (hrun : (run expected).val = ⟨m,ys⟩)
    (hread : ∀ x, (read expected x).val = f x) :
    (runMeasure prep run read).val =
      eventFrequency ys (plusEvent ∘ f) - eventFrequency ys (minusEvent ∘ f) := by
  simp only [runMeasure,bind_val,hprep,cmapM_val,hread]
  rw [hrun]
  exact diff_val f ys

private theorem measured_events {I : Type} [DecidableEq I] [Fintype I]
    {J : Slot → Type} [∀ k, Fintype (J k)] {b : ℕ}
    (B : MixedInput I Slot J b) (io : Order I) (js : ∀ k, Order (J k))
    (M V : Slot → ℕ) {ε : ℚ} (he : 0 < ε) (hd : B.ClearsAt M) :
    let ys := (B.batchAt io dOrder js M V O (half_bounds (I:=I)) q he).val.2
    (runMeasure (B.prepareAt io dOrder M V q)
      (B.runWords dOrder O io js (half_bounds (I:=I)) q he) (B.cansFrom dOrder js)).val =
      eventFrequency ys (plusEvent ∘ B.answer) - eventFrequency ys (minusEvent ∘ B.answer) :=
  pipeline (I:=I) (m:=termsAt io dOrder V he)
    (B.prepareAt io dOrder M V q)
    (B.runWords dOrder O io js (half_bounds (I:=I)) q he)
    (B.cansFrom dOrder js) (B.expectedAt dOrder M V q)
    (B.batchAt io dOrder js M V O (half_bounds (I:=I)) q he).val.2
    B.answer (B.prepareAt_val io dOrder M V q)
    (B.runAt_val io dOrder js M V O (half_bounds (I:=I)) q he)
    (B.readAnswersAt (q:=q) dOrder js M V hd)
theorem measure_val (B : MixedInput (Pair n) Slot (dJ J n) (max 1 d))
    (w : ℕ) {ε : ℚ} (he : 0 < ε) (hd : B.ClearsAt (lift D 1)) :
    let ys := (B.batchAt (dIO n) dOrder (dJS jo) (lift D 1) (lift U w) O
      (half_bounds (I:=Pair n)) q he).val.2
    (measure D U O q jo B w he).val = eventFrequency ys (plusEvent ∘ B.answer) -
      eventFrequency ys (minusEvent ∘ B.answer) := by
  exact measured_events O q B (dIO n) (dJS jo) (lift D 1) (lift U w) he hd

/-- Charge the formation of both copies and the exact computed weight
bound before the one common selection/readout pass. -/
theorem slice_eq :
    let z := measure D U O q jo (double P j u l) (2*j+l+1) (tol_pos ht j)
    slice P D U O q jo ht j u l =
      ⟨z.val, doubleReads (P.sourceSize D U q) n + (sliceNumbers τ j l).cost +
        (weightBound j l).cost + z.cost⟩ := by
  simp only [slice,withSlice_eq,bind_cost,bind_val,weightBound_val,sliceInput_eq,Nat.add_assoc]

theorem slice_spec (hd : P.ClearsAt D) (hu : P.RangeAt ordUnit D U)
    (hr : P.ReadAt ordUnit D U q R) (one : τ ≤ 1) :
    |(slice P D U O q jo ht j u l).val -
      (eventMass (fairLaw (I:=Pair n)) (plusEvent ∘ (double P j u l).answer) -
       eventMass (fairLaw (I:=Pair n)) (minusEvent ∘ (double P j u l).answer))| ≤ tol τ j := by
  have clear := clears P D j u l hd
  have run := (double P j u l).batchAt_spec (dIO n) dOrder (dJS jo) (lift D 1) (lift U (2*j+l+1))
    O (half_bounds (I:=Pair n)) q (tol_pos ht j) clear (range P D U j u l hd hu)
    (read P D U j u l hr) (tol_le_one ht one j)
  have a := abs_le.mp (run.2.2 plusEvent)
  have b := abs_le.mp (run.2.2 minusEvent)
  rw [bitLaw_half] at a b
  simp only [slice_eq,measure_val D U O q jo _ _ _ clear]
  rw [abs_le]
  exact ⟨by linarith [a.1,b.2],by linarith [a.2,b.1]⟩

end ThresholdCounting.Mixed.CertifiedDouble
