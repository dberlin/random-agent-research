module

public import AngularFamilyShortBatch

/-! Align the three raw strips needed for one output radius. In each strip
D is one spatial power ahead of E. A block receipt carries *integer* costs,
not rounded proportions of the allowance; adjacent receipts can therefore be
joined without losing any margin. -/

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Short.Batch
open Dot Dot.Acc Power Moments

/-- D at spatial power `j+2` and E at power `j+1` share the interior of the
same raw block. Off the left radial boundary both inputs are zero. -/
def align (bits a q i n : ℕ) : List Pair :=
  if q ≤ a then
    let xs := raw bits (a-q) (i+q) (n+1)
    List.zipWith (fun x y => (y.1,x.2)) xs xs.tail
  else List.replicate n (empty,empty)

private lemma adjacent (f : ℕ → Pair) (i n : ℕ) :
    List.zipWith (fun x y => (y.1,x.2)) (span f i (n+1)) (span f i (n+1)).tail =
      span (fun j => ((f (j+1)).1,(f j).2)) i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
      exact congrArg (((f (i+1)).1,(f i).2) :: ·) (ih (i+1))

private lemma shift_span {α : Type} (f : ℕ → α) (i n q : ℕ) :
    span f (i+q) n = span (fun j => f (j+q)) i n := by
  induction q generalizing i f with
  | zero => rfl
  | succ q ih => rw [Nat.add_succ,span_next,ih]; rfl

def raisedD (bits : ℕ) := raise (raise (fastDRow (samples bits) bits))
def raisedE (bits : ℕ) := raise (fastERow (samples bits))

private lemma align_eq (bits a q i n : ℕ) :
    align bits a q i n = span (fun j => (offset q (raisedD bits) a j,
      offset q (raisedE bits) a j)) i n := by
  unfold align
  split
  · next h =>
      simp only [raw_eq,adjacent,offset,ite_eq_left h]
      rw [shift_span]
      rfl
  · next h => simp only [offset,ite_eq_right h]; exact span_const _ i n

def finish (bits : ℕ) (d e : Mid.Powers) (a j : ℕ) (x y z : Pair) : ℤ × ℤ :=
  let left := combine 350 233 x.1 y.1
  let right := if 1 ≤ a then combine 350 233 y.1 z.1 else empty
  let rd := combine 350 233 left right
  let re := combine 350 233 x.2 y.2
  let td := blockRow (blockRow (target bits d)) a j
  let te := blockRow (target bits e) a j
  (cost (combine 10000 (-1) rd td), cost (combine 100 (-1) re te))

def costs (bits : ℕ) (d e : Mid.Powers) (a i n : ℕ) : List (ℤ × ℤ) :=
  let x := align bits a 0 i n
  let y := align bits a 1 i n
  let z := align bits a 2 i n
  List.zipWith (fun (j,r) (s,t) => finish bits d e a j r s t)
    (List.zipWith Prod.mk (span id i n) x) (List.zipWith Prod.mk y z)

def point (bits : ℕ) (d e : Mid.Powers) (a j : ℕ) : ℤ × ℤ :=
  (cost (stencilD (fastDRow (samples bits) bits) bits d a j),
   cost (stencilE (fastERow (samples bits)) bits e a j))

private lemma shifted (v : Rows) (a j : ℕ) :
    offset 1 (plusRow v) a j = if 1 ≤ a then combine 350 233 (offset 1 v a j)
      (offset 2 v a j) else empty := by
  cases a with
  | zero => rfl
  | succ a =>
      cases a with
      | zero => rfl
      | succ a => simp [offset,plusRow]

theorem costs_eq (bits : ℕ) (d e : Mid.Powers) (a i n : ℕ) :
    costs bits d e a i n = span (point bits d e a) i n := by
  simp only [costs,align_eq,zip_span,id_eq]
  apply congrArg (fun f => span f i n)
  funext j
  have zero (v : Rows) : offset 0 v a j = v a j := by simp [offset]
  simp only [finish,point,stencilD,stencilE,zero,raisedD,raisedE,← shifted]
  rfl

/-- One receipt is an equality for both channels and an exact half-open
spatial interval. No assumption about the size of the submitted costs. -/
def Receipt (bits : ℕ) (d e : Mid.Powers) (a i n : ℕ) (u v : ℤ) : Prop :=
  let xs := span (point bits d e a) i n
  (xs.map Prod.fst).sum = u ∧ (xs.map Prod.snd).sum = v

def total (bits : ℕ) (d e : Mid.Powers) (a i n : ℕ) : ℤ × ℤ :=
  let xs := costs bits d e a i n
  ((xs.map Prod.fst).sum,(xs.map Prod.snd).sum)

variable {bits a i n m : ℕ} {d e : Mid.Powers} {u v x y : ℤ}

theorem receipt (h : total bits d e a i n = (u,v)) : Receipt bits d e a i n u v := by
  simpa only [total,costs_eq,Prod.mk.injEq,Receipt] using h

private lemma span_add {α : Type} (f : ℕ → α) (i n m : ℕ) :
    span f i (n+m) = span f i n ++ span f (i+n) m := by
  induction n generalizing i with
  | zero => simp [span]
  | succ n ih => rw [Nat.succ_add,span,span,ih,List.cons_append,show i+1+n = i+n.succ by omega]

theorem Receipt.join (h : Receipt bits d e a i n u v)
    (k : Receipt bits d e a (i+n) m x y) : Receipt bits d e a i (n+m) (u+x) (v+y) := by
  simp only [Receipt,span_add,List.map_append,List.sum_append,h.1,h.2,k.1,k.2,and_self]

private lemma sum_span (f : ℕ → ℤ) (n : ℕ) : (span f 0 n).sum = tally f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [span_add,List.sum_append,ih,tally,Nat.zero_add,span,span,List.sum_cons,
      List.sum_nil,add_zero]

theorem Receipt.paid (h : Receipt bits d e a 0 (width a) u v)
    (hb : 64 ≤ bits) (hu : bits ≤ 2304)
    (hd : 1000000*u ≤ paymentD a * (2^bits*denominator*(100000000*(50*base))))
    (he : 1000000*v ≤ paymentE a * (2^bits*denominator*(10000*(50*base)))) : Paid d e a := by
  apply scan_sound (start := a) (count := 1) hb hu _ le_rfl (by omega)
  simp only [Receipt,map_span,sum_span,point] at h
  simp only [scan,List.range_one,List.all_cons,List.all_nil,Bool.and_true,Nat.add_zero,
    scanD,scanE,test,fastSamples_eq,Bool.and_eq_true,decide_eq_true_eq,h.1,h.2]
  exact ⟨hd,he⟩

end SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Short.Batch
