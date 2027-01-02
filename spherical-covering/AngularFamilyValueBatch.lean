module

public import AngularFamilyValueHigh
import all AngularFamilyWindow
import all AngularFamilyBatch

/-! Synchronized low-order comparison for U and V. Each pair (k,j)
prepares four integer rows, but only three moment streams: both positive
terms use exactly the same shifted sample. The two signed accumulators
stay separate through subtraction of the respective dyadic tables. -/

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.JetBatch
open Dot Power
open Batch (prepare block)

/-- Cache the consecutive recurrence window while preserving the original
stream on *all* indices, including shift 31 in the first row of a block. -/
def samples (bits start count : ℕ) : Samples :=
  let base := Moments.samples bits
  { base with M := fun m j =>
    let cached := (Moments.block bits start count).M m j
    fun l => if start-31 ≤ l ∧ l < start+count+1 then cached l else base.M m j l }

theorem samples_eq (bits start count : ℕ) : samples bits start count = Moments.samples bits := by
  have step (m j l : ℕ) : Moments.momentAt m j (l+2) =
      Moments.advance (m-j) j l (Moments.momentAt m j l) := by
    unfold Moments.momentAt
    rw [Moments.seriesAt]
  have h : (samples bits start count).M = (Moments.samples bits).M := by
    funext m j l
    simp only [samples]
    split
    · next hl => simp only [Moments.block,Moments.window_eq (step m j) hl.1 hl.2,Moments.samples]
    · rfl
  exact congrArg (fun m => { Moments.samples bits with M := m }) h

abbrev Rows := List Acc × List Acc

/-- Fused zipWith/unzip. The two lists have the same length by construction. -/
def update (f : ℕ → Acc → Acc → Acc × Acc) : ℕ → List Acc → List Acc → Rows
  | i, u::us, v::vs =>
    let a := f i u v
    let t := update f (i+1) us vs
    (a.1::t.1,a.2::t.2)
  | _, _, _ => ([],[])

def sweep (step : ℕ → Rows → Rows) : ℕ → Rows → Rows
  | 0, rs => rs
  | n+1, rs => sweep step n (step n rs)

def pair (s : Samples) (start count k j : ℕ) (rs : Rows) : Rows :=
  let d := k-j
  if start+count ≤ d ∨ d+1123 ≤ start then rs else
    let hu := prepare (factor h k j true)
    let hv := prepare (factor h k j false)
    let cv := prepare (factor c k j false)
    let bv := prepare (factor b k j false)
    let x := s.M (k+1) (j+1)
    let y := s.M (k+1) j
    let z := s.M k j
    update (fun i u v =>
      let shared := sample 1122 d i x
      let u' := hv.push (opposite (sample 1122 (d+1) i y)) u
      let v' := bv.push (opposite (sample 1122 d i z)) v
      (hu.push shared u',cv.push shared v')) start rs.1 rs.2

def rows (s : Samples) (start count : ℕ) : Rows :=
  let init := List.replicate count Acc.empty
  sweep (fun k => sweep (pair s start count k) (k+1)) 31 (init,init)

def check (s : Samples) (bits start count : ℕ) : Bool :=
  let rs := rows s start count
  let p := prepare (factor [price] 0 0 false)
  let m := prepare [denominator]
  let f := s.M 0 0
  Batch.allRows (fun i u =>
    let v := m.push (opposite (sample 1122 0 i f)) u
    let w := p.push (sample 1122 0 i (ValueDot.guideSample bits)) v
    JetCharge.test uTable 288 bits i w) start rs.1 &&
  Batch.allRows (fun i v => JetCharge.test vTable 244 bits i v) start rs.2

private def blocks (u v : ℕ → Acc) (start count : ℕ) : Rows :=
  (block u start count,block v start count)

private lemma update_blocks (g : ℕ → Acc → Acc) (f : ℕ → Acc → Acc)
    (u v : ℕ → Acc) (start count : ℕ) :
    update (fun i a b => (g i a,f i b)) start (block u start count) (block v start count) =
      blocks (fun i => g i (u i)) (fun i => f i (v i)) start count := by
  induction count generalizing start with
  | zero => rfl
  | succ n ih => simp only [blocks,block,update,ih]

private lemma pair_blocks (s : Samples) (start count k j : ℕ) (u v : ℕ → Acc) :
    pair s start count k j (blocks u v start count) =
      blocks (fun i => ValueDot.pair s i k j (u i))
        (fun i => BalanceDot.pair s i k j (v i)) start count := by
  unfold pair
  dsimp only
  split
  · next hs =>
      have ha (i) (hi : start ≤ i) (hi' : i < start+count) :
          ¬(k-j ≤ i ∧ i-(k-j) < 1122) := by omega
      have hb (i) (hi : start ≤ i) (hi' : i < start+count) :
          ¬(k-j+1 ≤ i ∧ i-(k-j+1) < 1122) := by omega
      refine Prod.ext (Batch.block_congr ?_) (Batch.block_congr ?_)
      · intro i hi hi'
        simp only [ValueDot.pair,sample,ite_eq_right (ha i hi hi'),ite_eq_right (hb i hi hi')]
        rfl
      intro i hi hi'
      simp only [BalanceDot.pair,sample,ite_eq_right (ha i hi hi')]
      rfl
  · exact update_blocks (fun i => ValueDot.pair s i k j) (fun i => BalanceDot.pair s i k j)
      u v start count

private lemma sweep_blocks (step : ℕ → Rows → Rows) (g f : ℕ → ℕ → Acc → Acc)
    (start count n : ℕ) (h : ∀ k u v, step k (blocks u v start count) =
      blocks (fun i => g i k (u i)) (fun i => f i k (v i)) start count) (u v : ℕ → Acc) :
    sweep step n (blocks u v start count) = blocks (fun i => Acc.foldRows (g i) n (u i))
      (fun i => Acc.foldRows (f i) n (v i)) start count := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih => rw [sweep,h,ih]; rfl

private lemma rows_blocks (s : Samples) (start count : ℕ) :
    rows s start count = blocks (fun i => Acc.foldRows
      (fun k => Acc.foldRows (ValueDot.pair s i k) (k+1)) 31 Acc.empty)
      (BalanceDot.dot s) start count := by
  dsimp only [rows]
  rw [Batch.block_empty]
  refine sweep_blocks _ (fun i k => Acc.foldRows (ValueDot.pair s i k) (k+1))
    (fun i k => Acc.foldRows (BalanceDot.pair s i k) (k+1)) start count 31 ?_
    (fun _ => Acc.empty) (fun _ => Acc.empty)
  intro k u v
  exact sweep_blocks _ (fun i => ValueDot.pair s i k) (fun i => BalanceDot.pair s i k)
    start count (k+1) (pair_blocks s start count k) u v

theorem check_iff (s : Samples) (bits start count : ℕ) : check s bits start count = true ↔
    (∀ i, start ≤ i → i < start+count → ValueDot.check s bits i = true) ∧
    (∀ i, start ≤ i → i < start+count → BalanceDot.check s bits i = true) := by
  simp only [check,rows_blocks,blocks,Bool.and_eq_true,Batch.allRows_iff]
  rfl

def test (bits start count : ℕ) : Bool :=
  decide (288 ≤ bits ∧ bits ≤ 2304) && check (samples bits start count) bits start count

def Covers (lo hi : ℕ) : Prop := ∀ i, lo ≤ i → i < hi →
  JetCharge.Certified uTable 288 i (uPower i) ∧ JetCharge.Certified vTable 244 i (vPower i)

theorem sound {bits start count : ℕ} (h : test bits start count = true) : Covers start (start+count) := by
  rw [test,Bool.and_eq_true,decide_eq_true_eq,samples_eq,check_iff] at h
  obtain ⟨⟨hl,hu⟩,h₁,h₂⟩ := h
  intro i hi hi'
  exact ⟨ValueDot.certified hl hu (Moments.valid hu) (h₁ i hi hi'),
    BalanceDot.certified (by omega) (Moments.valid hu i) (h₂ i hi hi')⟩

theorem Covers.join {l m n : ℕ} (ha : Covers l m) (hb : Covers m n) : Covers l n := by
  intro i hl hn
  rcases lt_or_ge i m with hi|hi
  · exact ha i hl hi
  exact hb i hi hn

/-- No integer replay beyond the first 256 radial powers is required. -/
theorem fits (h : Covers 0 256) : uTable.FitsJet taylorU ∧ vTable.FitsJet taylorV :=
  ⟨value_fits (value_charge_low fun i hi => (h i (Nat.zero_le _) hi).1),
    balance_fits (balance_charge_low fun i hi => (h i (Nat.zero_le _) hi).2)⟩

end SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.JetBatch
