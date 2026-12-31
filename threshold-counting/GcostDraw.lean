module

public import GuardList
public import GcostMainSolve
public import ClockStep

@[expose] public section

/-! The identity-kernel draws and supported recovery of Theorem 7. The initial
histogram is cached; a conditional estimate in the descent is a fresh run. -/

namespace ThresholdCounting.Gcost
open Counted ProductPanel ProjectionGuard.GuardPanel ProjectionGuard.GuardList
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 100000
set_option synthInstance.maxHeartbeats 500000

variable {D Ω : Type} [DecidableEq D] [Fintype D] [DecidableEq Ω] [Fintype Ω]

/-- A conditional estimator, including the cost of producing its entire table. -/
abbrev PrefixRun (D Ω : Type) := Finset D → (D → Bool) → Counted (Ω → ℚ)

def chooseBit (w : Bool → ℚ) (score : Bool → Counted ℚ) : Counted Bool := do
  tick (opCost (w false) 0)
  if w false = 0 then pure true else
    tick (opCost (w true) 0)
    if w true = 0 then pure false else
      cfirstMinimum (fun b => do cneg (← score b)) letters.head letters.tail

lemma chooseBit_val (w : Bool → ℚ) (score : Bool → Counted ℚ) :
    (chooseBit w score).val = pick w (fun b => (score b).val) := by
  unfold chooseBit pick
  by_cases h : w false = 0
  · simp [h]
  by_cases h' : w true = 0 <;> simp [h, h', cfirstMinimum_val]

abbrev pickB (c g : ℕ) := 2 * (4*g+5)^2 + (2 * (c + (4*g+5)^2) + (4*g+5)^2 + 1)

lemma chooseBit_cost {w : Bool → ℚ} {score : Bool → Counted ℚ} {c g : ℕ}
    (hw : ∀ b, Fits (w b) g) (hc : ∀ b, (score b).cost ≤ c)
    (hg : ∀ b, Fits (score b).val g) : (chooseBit w score).cost ≤ pickB c g := by
  have hf := opCost_le' (hw false) Fits.zero le_rfl le_rfl
  have ht := opCost_le' (hw true) Fits.zero le_rfl le_rfl
  have h := cfirstMinimum_cost (fun b => do cneg (← score b)) letters.head letters.tail
    (c := c + (4*g+5)^2) (s := g)
    (fun b => Nat.add_le_add (hc b) (opCost_le' (hg b) Fits.zero le_rfl le_rfl))
    (fun b => (hg b).neg)
  rw [show letters.tail.length = 1 from rfl, one_mul] at h
  unfold chooseBit pickB
  simp only [bind_cost, tick_cost]
  split
  · rw [pure_cost]; omega
  · simp only [bind_cost, tick_cost]; split
    · rw [pure_cost]; omega
    · omega

variable (μ : D → Bool → ℚ) (run : PrefixRun D Ω)

/-- Charge the prefix and word updates, the requested entry of the law, and
both zero-mass tests before comparing conditional probabilities. -/
def crecover (o : Ω) : List D → Counted (D → Bool)
  | [] => pure (fun _ => false)
  | i :: is => do
    let x ← crecover o is
    tick (2 * (Fintype.card D + 1))
    let b ← chooseBit (μ i) (fun b => do
      let a ← run (insert i is.toFinset) (Function.update x i b)
      tick (Fintype.card Ω + Fintype.card D + 1)
      pure (a o))
    pure (Function.update x i b)

omit [DecidableEq Ω] in
lemma crecover_val (o : Ω) (l : List D) :
    (crecover μ run o l).val = recover μ (fun s x => (run s x).val) o l := by
  induction l with
  | nil => rfl
  | cons i is ih => simp only [crecover, recover, bind_val, pure_val, chooseBit_val, ih]

abbrev recoveryB (v k c g : ℕ) := 2 * (v + 1) + pickB (c + (k + v + 1)) g

omit [DecidableEq Ω] in
lemma crecover_cost {c g : ℕ} (hw : ∀ i b, Fits (μ i b) g)
    (hc : ∀ s x, (run s x).cost ≤ c) (hg : ∀ s x o, Fits ((run s x).val o) g)
    (o : Ω) (l : List D) :
    (crecover μ run o l).cost ≤ l.length * recoveryB (Fintype.card D) (Fintype.card Ω) c g := by
  induction l with
  | nil => simp [crecover]
  | cons i is ih =>
    rw [crecover, List.length_cons, Nat.succ_mul is.length]
    refine bind_add_le _ _ ih ?_
    unfold recoveryB
    refine bind_add_le _ _ le_rfl ?_
    rw [bind_cost, pure_cost, Nat.add_zero]
    refine chooseBit_cost (hw i) (fun b => ?_) (fun b => hg _ _ o)
    simp only [bind_cost, tick_cost, pure_cost, Nat.add_zero]
    exact Nat.add_le_add (hc _ _) le_rfl

variable (roster : Roster Ω)

def csample (m : ℕ) : Counted (Fin m → D → Bool) := do
  let w ← run ∅ (fun _ => false)
  let r ← crationalDraws roster diagonal (fun o => pure (w o)) m
  -- Generate the draw indices before traversing them and storing the recovered words.
  tick (lengthScan m)
  ctotal (fun _ => false) (fun j => do
    tick (m + 1)
    crecover μ run (r.2 j) (panelOrder D).items)

lemma csample_val (m : ℕ) :
    (csample μ run roster m).val = ProjectionGuard.GuardList.sample roster μ (fun s x => (run s x).val) m := by
  simp only [csample, bind_val, crationalDraws_val, pure_val, ctotal_val, crecover_val,
    ProjectionGuard.GuardList.sample]

abbrev sampleB (v k m c g : ℕ) :=
  c + (m * drawB k m 0 g 0 + (lengthScan m + m * (m + 1 + v * recoveryB v k c g + 1)))

lemma csample_cost {c g : ℕ} (hw : ∀ i b, Fits (μ i b) g)
    (hc : ∀ s x, (run s x).cost ≤ c) (hg : ∀ s x o, Fits ((run s x).val o) g)
    (m : ℕ) : (csample μ run roster m).cost ≤ sampleB (Fintype.card D) (Fintype.card Ω) m c g := by
  unfold csample sampleB
  refine bind_add_le _ _ (hc _ _) ?_
  have hd (p q : Ω) : Fits (diagonal p q) 0 := by
    unfold diagonal; split; exact Fits.one; exact Fits.zero
  refine bind_add_le _ _ (crationalDraws_cost (a := roster) (K := diagonal)
    (w := fun p => pure ((run ∅ (fun _ => false)).val p)) (cw := 0) (Ws := g) (Ks := 0)
    roster.length.le (fun _ => le_rfl) (hg ∅ (fun _ => false)) hd m le_rfl) ?_
  · refine bind_add_le _ _ le_rfl ?_
    refine (ctotal_cost _ _ (c := m + 1 + Fintype.card D *
      recoveryB (Fintype.card D) (Fintype.card Ω) c g) fun j => ?_).trans_eq (by rw [Fintype.card_fin])
    refine bind_add_le _ _ le_rfl ?_
    exact (crecover_cost μ run hw hc hg _ _).trans_eq (by rw [Order.length])

lemma sample_poly {T v k m c g : ℕ} (h : 2 ≤ T) (hv : v ≤ T) (hk : k ≤ T)
    (hm : m ≤ T) (hc : c ≤ T) (hg : g ≤ T) : sampleB v k m c g ≤ T ^ 80 := by
  have : Fact (2 ≤ T) := ⟨h⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw T 1 v 1 0 := ⟨by simpa using hv⟩
  have : Pw T 1 k 1 0 := ⟨by simpa using hk⟩
  have : Pw T 1 m 1 0 := ⟨by simpa using hm⟩
  have : Pw T 1 c 1 0 := ⟨by simpa using hc⟩
  have : Pw T 1 g 1 0 := ⟨by simpa using hg⟩
  exact Pw.bound1 T _ h (by decide)

end
end ThresholdCounting.Gcost
