module

public import AngularFamilyDot

/-! Transpose the coefficient computation: sweep each pair (k,j) once,
updating the contiguous block of signed accumulators. Only the three
parameter rows of the current pair and the accumulators are needed. The
moment streams are shared closures, read in increasing radial order. -/

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Batch
open Dot Power IntegerMatrix

/-- Both the signed midpoint computation and the propagated input error
reuse the same row, independently of the radial order. -/
structure Prepared where
  data : List ℤ
  mass : ℤ

def prepare (p : List ℤ) : Prepared := ⟨p,Edge.mass p⟩

def Prepared.push (p : Prepared) (v : Ball) (u : Dot.Acc) : Dot.Acc :=
  ⟨if v.mid = 0 then u.mid else axpy v.mid p.data u.mid,
   if v.err = 0 then u.err else v.err * p.mass + u.err⟩

/-- Transform a block directly. No list of indices or intermediate products. -/
def update (f : ℕ → Dot.Acc → Dot.Acc) : ℕ → List Dot.Acc → List Dot.Acc
  | _, [] => []
  | i, u::us => f i u :: update f (i+1) us

def sweep (step : ℕ → List Dot.Acc → List Dot.Acc) : ℕ → List Dot.Acc → List Dot.Acc
  | 0, us => us
  | n+1, us => sweep step n (step n us)

/-- The shifted X(·,j+1), X(·,j) and M(·,j) vanish simultaneously outside
[d,d+1122), where d = k−j. Skip that pair before expanding any factors. -/
def pair (s : Samples) (start count k j : ℕ) (us : List Dot.Acc) : List Dot.Acc :=
  let d := k-j
  if start+count ≤ d ∨ d+1122 ≤ start then us else
    let a := prepare (factor h k j true)
    let b := prepare (factor h k j false)
    let e := prepare (factor c k j false)
    let x := s.X (k+1) (j+1)
    let y := s.X (k+1) j
    let m := s.M (k+1) j
    update (fun i u =>
      let v := e.push (opposite (sample 1122 d i m)) u
      let w := b.push (opposite (sample 1121 (d+1) i y)) v
      a.push (sample 1121 d i x) w) start us

def rows (s : Samples) (start count : ℕ) : List Dot.Acc :=
  sweep (fun k => sweep (pair s start count k) (k+1)) 31 (List.replicate count Dot.Acc.empty)

def allRows (f : ℕ → Dot.Acc → Bool) : ℕ → List Dot.Acc → Bool
  | _, [] => true
  | i, u::us => f i u && allRows f (i+1) us

/-- Finish and test each accumulator as it is consumed. Both the price
row and the table alignment scale are computed outside the loop. -/
def check (s : Samples) (b start count : ℕ) : Bool :=
  if count = 0 then true else
    let p := prepare (factor [price] 0 0 false)
    let m := prepare [denominator]
    let t := Dot.scale b
    let x := s.X 0 0
    let g := s.G
    allRows (fun i u =>
      let v := m.push (opposite (sample 1121 0 i x)) u
      let w := p.push (sample 1121 0 i g) v
      let err := Edge.mass (axpy (-t) ((uxTable.rows[i]?.getD []).take 25) w.mid) + w.err
      Charge.check i t err) start (rows s start count)

private def block (f : ℕ → Dot.Acc) : ℕ → ℕ → List Dot.Acc
  | _, 0 => []
  | i, n+1 => f i :: block f (i+1) n

private lemma block_empty (start count : ℕ) :
    List.replicate count Dot.Acc.empty = block (fun _ => Dot.Acc.empty) start count := by
  induction count generalizing start with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,block,ih (start+1)]

private lemma update_block (g : ℕ → Dot.Acc → Dot.Acc) (f : ℕ → Dot.Acc) (start count : ℕ) :
    update g start (block f start count) = block (fun i => g i (f i)) start count := by
  induction count generalizing start with
  | zero => rfl
  | succ n ih => rw [block,update,ih,block]

private lemma block_congr {f g : ℕ → Dot.Acc} {start count : ℕ}
    (h : ∀ i, start ≤ i → i < start+count → f i = g i) :
    block f start count = block g start count := by
  induction count generalizing start with
  | zero => rfl
  | succ n ih =>
    rw [block,block,h _ le_rfl (by omega)]
    exact congrArg (_ :: ·) (ih fun i _ _ => h i (by omega) (by omega))

private lemma pair_block (s : Samples) (start count k j : ℕ) (f : ℕ → Dot.Acc) :
    pair s start count k j (block f start count) =
      block (fun i => Dot.pair s i k j (f i)) start count := by
  unfold pair
  dsimp only
  split
  · next hskip =>
      apply block_congr
      intro i hi hj
      have hm : ¬(k-j ≤ i ∧ i-(k-j) < 1122) := by omega
      have hx : ¬(k-j ≤ i ∧ i-(k-j) < 1121) := by omega
      have hy : ¬(k-j+1 ≤ i ∧ i-(k-j+1) < 1121) := by omega
      simp only [Dot.pair,sample,ite_eq_right hm,ite_eq_right hx,ite_eq_right hy]
      rfl
  · rw [update_block]
    rfl

private lemma sweep_block (step : ℕ → List Dot.Acc → List Dot.Acc)
    (g : ℕ → ℕ → Dot.Acc → Dot.Acc) (start count n : ℕ)
    (h : ∀ k (f : ℕ → Dot.Acc), step k (block f start count) =
      block (fun i => g i k (f i)) start count) (f : ℕ → Dot.Acc) :
    sweep step n (block f start count) =
      block (fun i => Dot.Acc.foldRows (g i) n (f i)) start count := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [sweep,h,ih]; rfl

private lemma rows_block (s : Samples) (start count : ℕ) :
    rows s start count = block (fun i => Dot.Acc.foldRows
      (fun k => Dot.Acc.foldRows (Dot.pair s i k) (k+1)) 31 Dot.Acc.empty) start count := by
  rw [rows,block_empty]
  refine sweep_block _ (fun i k => Dot.Acc.foldRows (Dot.pair s i k) (k+1)) _ _ _ ?_ _
  intro k f
  exact sweep_block _ (fun i => Dot.pair s i k) _ _ _ (pair_block s start count k) f

private lemma allRows_iff (g : ℕ → Dot.Acc → Bool) (f : ℕ → Dot.Acc) (start count : ℕ) :
    allRows g start (block f start count) = true ↔
      ∀ i, start ≤ i → i < start+count → g i (f i) = true := by
  induction count generalizing start with
  | zero => simp only [block,allRows,true_iff]; intro i _ _; omega
  | succ n ih =>
    rw [block,allRows,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨h,hs⟩ i hlo hhi
      rcases hlo.eq_or_lt with rfl | h'
      · exact h
      · exact hs i h' (by omega)
    intro h
    exact ⟨h start le_rfl (by omega),fun i _ _ => h i (by omega) (by omega)⟩

/-- Exact agreement even for arbitrary sample streams and precisions.
Analytic validity is needed only for `certified`, not this equivalence. -/
theorem check_iff (s : Samples) (b start count : ℕ) :
    check s b start count = true ↔
      ∀ i, start ≤ i → i < start+count → Dot.check s b i = true := by
  unfold check
  split
  · next h => simp only [h,true_iff]; intro i _ _; omega
  · dsimp only
    rw [rows_block,allRows_iff]
    rfl

theorem certified {s : Samples} {b start count : ℕ} (hb : 240 ≤ b)
    (hs : ∀ i, start ≤ i → i < start+count → s.Valid b i)
    (hc : check s b start count = true) (i : ℕ) (hlo : start ≤ i) (hhi : i < start+count) :
    ∃ t e, Charge.Enclosed i t e ∧ Charge.check i t e = true :=
  Dot.certified hb (hs i hlo hhi) ((check_iff s b start count).mp hc i hlo hhi)

end SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Batch
