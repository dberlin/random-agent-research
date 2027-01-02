module

public import AngularFamilyShortCheck

/-! Signed raw coefficients in contiguous spatial blocks. Each active diagonal
prepares its parameter factors once and consumes the two parity recurrences as
lists. The two channels advance together, in the original descending order.
The first spatial power used by either stencil is one; the block origin `i`
therefore labels raw power `i+1`, with lagged samples at `i`. -/

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Short.Batch
open Dot Dot.Acc Power Moments
open SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Batch (prepare)

variable {α β γ : Type}

def span (f : ℕ → α) : ℕ → ℕ → List α
  | _, 0 => []
  | i, n+1 => f i :: span f (i+1) n

lemma map_span (g : α → β) (f : ℕ → α) (i n : ℕ) :
    (span f i n).map g = span (fun j => g (f j)) i n := by
  induction n generalizing i <;> simp [span, *]

lemma zip_span (op : α → β → γ) (f : ℕ → α) (g : ℕ → β) (i n : ℕ) :
    List.zipWith op (span f i n) (span g i n) = span (fun j => op (f j) (g j)) i n := by
  induction n generalizing i <;> simp [span, *]

lemma span_next (f : ℕ → α) (i n : ℕ) : span f (i+1) n = span (fun j => f (j+1)) i n := by
  induction n generalizing i <;> simp [span, *]

/-- The only rounding occurs after advancing the 2304-bit parity stream. -/
def stream (bits m j i n : ℕ) : List Ball :=
  let p := momentAt m j
  (collect (m-j) j n i (p i) (p (i+1))).map (quantize bits)

private lemma stream_eq (bits m j i n : ℕ) :
    stream bits m j i n = span ((samples bits).M m j) i n := by
  have step (l : ℕ) : momentAt m j (l+2) = advance (m-j) j l (momentAt m j l) := by
    unfold momentAt; rw [seriesAt]
  unfold stream
  dsimp only
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [collect,List.map_cons,← step,ih,span]; rfl

abbrev Pair := Acc × Acc

def keep (i : ℕ) (v : Ball) : Ball := if i < 176 then v else ⟨0,0⟩

private lemma current (bits m j i : ℕ) :
    keep (i+1) ((samples bits).M m j (i+1)) = sampleM (samples bits) m j 0 (i+1) := by
  simp only [keep,sampleM,sample,Nat.zero_le,Nat.sub_zero,true_and]

private lemma previous (bits m j i : ℕ) :
    keep i ((samples bits).M m j i) = sampleM (samples bits) m j 1 (i+1) := by
  simp only [keep,sampleM,sample,Nat.le_add_left,Nat.add_sub_cancel,true_and]

/-- Only the two diagonals `k-j=a` and `k-j+1=a` are live. -/
def step (bits a i n k j : ℕ) (rows : List Pair) : List Pair :=
  if a = k-j then
    let C := prepare (factor c k j false)
    let H := prepare (factor h k j true)
    let B := prepare (factor b k j false)
    let xy := List.zipWith Prod.mk (stream bits (k+1) j i n) (stream bits (k+1) (j+1) (i+1) n)
    let iz := List.zipWith Prod.mk (span id i n) (stream bits k j (i+1) n)
    List.zipWith (fun ((l,z),x,y) (d,e) =>
      let u := amplitude a (l+1)
      let s := keep l x
      let t := keep (l+1) y
      let v := C.push (times (-(50*u)) s) d
      let w := C.push (times (11*u) s) e
      let r := B.push (times (-50*u) (keep (l+1) z)) w
      (H.push (times (50*u) t) v, C.push (times (50*u) t) r))
      (List.zipWith Prod.mk iz xy) rows
  else if a = k-j+1 then
    let C := prepare (factor c k j false)
    let H := prepare (factor h k j false)
    List.zipWith (fun (l,x) (d,e) =>
      let u := amplitude a (l+1)
      let s := keep (l+1) x
      let v := times (50*u) s
      (H.push (opposite v) (C.push v d), C.push (times (-11*u) s) e))
      (List.zipWith Prod.mk (span id i n) (stream bits (k+1) j (i+1) n)) rows
  else rows

def pairs (f g : ℕ → Acc) (i n : ℕ) := span (fun l => (f (l+1),g (l+1))) i n

private lemma step_eq (bits a i n k j : ℕ) (f g : ℕ → Acc) :
    step bits a i n k j (pairs f g i n) =
      pairs (fun l => dStep (samples bits) a l k j (f l))
        (fun l => eStep (samples bits) a l k j (g l)) i n := by
  unfold step pairs
  split_ifs with h₁ h₂
  · simp only [stream_eq,span_next,zip_span,id_eq,current,previous,dStep,eStep,ite_eq_left h₁]
    rfl
  · simp only [stream_eq,span_next,zip_span,id_eq,current,dStep,eStep,ite_eq_right h₁,ite_eq_left h₂]
    rfl
  · simp only [dStep,eStep,ite_eq_right h₁,ite_eq_right h₂]

def sweep (op : ℕ → List Pair → List Pair) : ℕ → List Pair → List Pair
  | 0, rows => rows
  | k+1, rows => sweep op k (op k rows)

private lemma sweep_eq (op : ℕ → List Pair → List Pair) (d e : ℕ → ℕ → Acc → Acc)
    (i n k : ℕ) (h : ∀ j f g, op j (pairs f g i n) =
      pairs (fun l => d l j (f l)) (fun l => e l j (g l)) i n) (f g : ℕ → Acc) :
    sweep op k (pairs f g i n) = pairs (fun l => foldRows (d l) k (f l))
      (fun l => foldRows (e l) k (g l)) i n := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih => rw [sweep,h,ih]; rfl

/-- Off-support radial rows require neither seeds nor a sweep. -/
def raw (bits a i n : ℕ) : List Pair :=
  if a < 32 then
    let init := pairs (start (samples bits) bits a) (fun _ => empty) i n
    let rows := sweep (fun k => sweep (step bits a i n k) (k+1)) 31 init
    List.zipWith (fun l r => if l+1 < 177 then r else (empty,empty)) (span id i n) rows
  else List.replicate n (empty,empty)

lemma span_const (x : α) (i n : ℕ) : List.replicate n x = span (fun _ => x) i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,span,ih (i+1)]

theorem raw_eq (bits a i n : ℕ) :
    raw bits a i n = span (fun l => (fastDRow (samples bits) bits a (l+1),
      fastERow (samples bits) a (l+1))) i n := by
  simp only [fastDRow_eq,fastERow_eq,rawDRow,rawERow]
  unfold raw
  split
  · next ha =>
      dsimp only
      rw [sweep_eq _ (fun l k => foldRows (dStep (samples bits) a l k) (k+1))
        (fun l k => foldRows (eStep (samples bits) a l k) (k+1)) i n 31
        (fun k => sweep_eq _ _ _ i n (k+1) (step_eq bits a i n k)),pairs,zip_span]
      simp only [id_eq,ha,true_and]
      apply congrArg (fun f => span f i n)
      funext l
      split <;> rfl
  · next ha => simp only [ha,false_and,↓reduceIte]; exact span_const _ i n

end SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Short.Batch
