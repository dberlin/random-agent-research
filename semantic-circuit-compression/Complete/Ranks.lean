module
public import Capacity
@[expose] public section
namespace BinaryBound
open Finset

structure Span (α : Type) where
  start : ℕ
  width : ℕ
  obj : α

namespace Span
variable {α β : Type}
def Inside (a : Span α) (x : ℕ) := a.start ≤ x ∧ x < a.start + a.width
structure Good (a : Span α) (dec : ℕ → Span α) (bound : ℕ) : Prop where
  pos : 0 < a.width
  fit : a.start+a.width ≤ bound
  correct : ∀ x, a.Inside x → dec x = a

def shift (a : Span α) (n : ℕ) := {a with start := n+a.start}

def rect (n : ℕ) (op : α → α → β) (a b : Span α) : Span β :=
  ⟨a.start*n+a.width*b.start,a.width*b.width,op a.obj b.obj⟩

def rectD (n : ℕ) (op : α → α → β) (f g : ℕ → Span α) (x : ℕ) :=
  let a := f (x/n)
  rect n op a (g ((x-a.start*n)/a.width))

theorem coord {x s w b v : ℕ} (hw : 0<w) (l : s+w*b ≤ x) (r : x<s+w*b+w*v) :
    b ≤ (x-s)/w ∧ (x-s)/w < b+v := by
  rw [Nat.le_div_iff_mul_le hw,Nat.div_lt_iff_lt_mul hw, Nat.add_mul, Nat.mul_comm b, Nat.mul_comm v]; omega

variable {a b : Span α} {f g : ℕ → Span α} {m n : ℕ}
theorem Good.rect (ha : a.Good f m) (hb : b.Good g n) (op : α → α → β) :
    (Span.rect n op a b).Good (rectD n op f g) (m*n) := by
  have r : a.start*n+a.width*b.start+a.width*b.width ≤ (a.start+a.width)*n := by
    rw [Nat.add_mul, Nat.add_assoc, ← Nat.mul_add]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hb.fit) _
  refine ⟨Nat.mul_pos ha.pos hb.pos,r.trans (Nat.mul_le_mul_right _ ha.fit),?_⟩
  intro x hx
  change a.start*n+a.width*b.start ≤ x ∧ x < a.start*n+a.width*b.start+a.width*b.width at hx
  have hn := hb.pos.trans_le (Nat.le_add_left .. |>.trans hb.fit)
  have h : a.Inside (x/n) := by
    unfold Inside; rw [Nat.le_div_iff_mul_le hn,Nat.div_lt_iff_lt_mul hn]; omega
  simp only [rectD,ha.correct _ h,hb.correct _ (coord ha.pos hx.1 hx.2)]

/-- A shifted triangle includes the diagonal: two disjoint subgraphs may
have the same shape and reference word but different gate labels. -/
def row (u i : ℕ) := (i*i + 2*u*i + 1)/2

def tri (u : ℕ) (op : α → α → β) (a b : Span α) : Span β :=
  ⟨row u a.start+a.width*b.start,a.width*b.width,op a.obj b.obj⟩

def triD (u : ℕ) (op : α → α → β) (f : ℕ → Span α) (x : ℕ) :=
  let a := f ((2*x+u*u).sqrt-u)
  tri u op a (f ((x-row u a.start)/a.width))

theorem row_mono (u) : Monotone (row u) := by
  intro i j h; unfold row; apply Nat.div_le_div_right; gcongr

theorem Good.tri {u : ℕ} (ha : a.Good f m) (hb : b.Good f m) (op : α → α → β)
    (h : b.start ≤ a.start) (w : a.width ≤ 2*u) :
    (Span.tri u op a b).Good (triD u op f) (row u m) := by
  have endb : b.start+b.width ≤ a.start+a.width := by
    by_contra! bad
    have e := (ha.correct a.start ⟨le_rfl,by have := ha.pos; omega⟩).symm.trans
      (hb.correct a.start ⟨h,by omega⟩)
    rw [e] at bad; omega
  have r : row u a.start+a.width*b.start+a.width*b.width ≤ row u (a.start+a.width) := by
    have t := Nat.mul_le_mul_left a.width endb
    have j := Nat.mul_le_mul_right a.width w
    unfold row; rw [Nat.mul_add] at t; ring_nf at *; omega
  refine ⟨Nat.mul_pos ha.pos hb.pos,r.trans (row_mono _ ha.fit),?_⟩
  intro x hx
  change row u a.start+a.width*b.start ≤ x ∧ x < row u a.start+a.width*b.start+a.width*b.width at hx
  have e : row u a.start ≤ x ∧ x < row u (a.start+a.width) := by omega
  unfold row at e
  have l : u+a.start ≤ (2*x+u*u).sqrt := Nat.le_sqrt.mpr (by nlinarith [show a.start*a.start+2*u*a.start ≤ 2*x by omega])
  have p : (2*x+u*u).sqrt < u+(a.start+a.width) := Nat.sqrt_lt.mpr (by
    nlinarith [show 2*x < (a.start+a.width)*(a.start+a.width)+2*u*(a.start+a.width) by omega])
  have q : a.Inside ((2*x+u*u).sqrt-u) := by unfold Inside; omega
  simp only [triD,ha.correct _ q,hb.correct _ (coord ha.pos hx.1 hx.2)]
end Span

inductive Shape where
  | leaf (idx : ℕ)
  | node (shared : Bool) (l r : Shape)

def half (c d i : ℕ) := if i=0 ∧ d<c then 19 else 22*44^i

theorem volume_step (c d i : ℕ) : volume c d (i+1) = alphabet c d * volume c (d+1) i := by
  unfold volume; rw [prod_range_succ', mul_comm]; simp [Nat.add_assoc, Nat.add_comm 1]

theorem volume_gap {c d i : ℕ} (hd : 3 ≤ d) :
    volume c d (i+1)+half c d i ≤ volume c (d+i+1) (i+1) := by
  rw [volume_step,volume_step]
  cases i with
  | zero => simp [volume,half,alphabet]; split <;> omega
  | succ i =>
    have h : 44^(i+1) ≤ volume c (d+1) (i+1) := by
      unfold volume
      rw [← card_range (i+1)] -- compare against a constant product
      simp only [card_range]
      have t : (∏ _ ∈ range (i+1), 44 : ℕ) ≤ ∏ j ∈ range (i+1), alphabet c (d+1+j) :=
        prod_le_prod (by intro j _; unfold alphabet; omega)
      simpa using t
    simp only [half,Nat.succ_ne_zero,false_and,ite_false]
    calc
      _ ≤ (alphabet c d + 22) * volume c (d+1) (i+1) := by
        rw [Nat.add_mul]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _
      _ ≤ _ := Nat.mul_le_mul (by unfold alphabet; omega) (volume_mono _ _ (by omega))

theorem room {d c i : ℕ} (hd : 3 ≤ d) (p : paired c d i i) :
    Span.row (half c d i) (capacity c d i) ≤ share c d i i := by
  have hh : overhead c d i = 1 := by unfold overhead; rw [ite_eq_right]; unfold paired cross at *; omega
  have he : overhead c d (i+i+1) = 1 := ite_eq_right p.2
  have vol : volume c d (i+i+2)=volume c d (i+1) * volume c (d+i+1) (i+1) := by
    unfold volume; rw [show i+i+2=i+1+(i+1) by omega, prod_range_add]; simp [Nat.add_assoc]
  have g := volume_gap (c:=c) (i:=i) hd
  have t : cat i * volume c d (i+1) + half c d i ≤ cat i * volume c (d+i+1) (i+1) := by
    have := Nat.mul_le_mul_left (cat i) g
    rw [Nat.mul_add] at this
    exact le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (cat_pos i)) _) this
  unfold Span.row capacity share; rw [hh,he,vol]
  have w := Nat.mul_le_mul_left (4*cat i*volume c d (i+1)) t
  ring_nf at w ⊢
  omega

def leafSpan (c x : ℕ) : Span Shape :=
  ⟨2 * alphabet c x, if x < c then 38 else 44,.leaf x⟩

def leafD (c z : ℕ) := leafSpan c (if z<38*c then z/38 else c+(z-38*c)/44)

theorem leaf_good {x d : ℕ} (c) (h : x < d) : (leafSpan c x).Good (leafD c) (capacity c d 0) := by
  have e : overhead c d 0 = 1 := by unfold overhead cross; split <;> omega
  simp only [capacity, e, cat_zero, volume]
  refine ⟨by unfold leafSpan; simp; split <;> omega,?_,?_⟩
  · simp [leafSpan,alphabet]; split <;> omega
  · intro z hz
    simp only [Span.Inside,leafSpan,alphabet] at hz
    unfold leafD; congr 1; split_ifs at * <;> omega

def chooseSplit (c d k z : ℕ) := Nat.findGreatest (fun i => offset c d k i ≤ z) k

theorem offset_mono (c d k) : Monotone (offset c d k) := by
  intro i j h; exact sum_le_sum_of_subset (range_mono h)

theorem choose_eq {c d k i z : ℕ} (hi : i ≤ k)
    (l : offset c d k i ≤ z) (r : z < offset c d k i + block c d i (k-i)) :
    chooseSplit c d k z = i := by
  have t := Nat.findGreatest_spec (P:=fun i => offset c d k i ≤ z) hi l
  have e : i ≤ chooseSplit c d k z := Nat.le_findGreatest hi l
  change offset c d k (chooseSplit c d k z) ≤ z at t
  by_contra! bad
  have g := (offset_mono c d k (show i+1 ≤ chooseSplit c d k z by omega)).trans t
  unfold offset at g r; rw [sum_range_succ] at g; omega

def unrank (c d : ℕ) : ℕ → ℕ → Span Shape
  | 0 => leafD c
  | k+1 => fun z =>
    let i := chooseSplit c d k z
    have _hi : i ≤ k := Nat.findGreatest_le _
    let j := k-i
    let a := offset c d k i
    let v := if paired c d i j then
        Span.triD (half c d i) (.node true) (unrank c d i) (z-a)
      else
        Span.rectD (capacity c (d+i) j) (.node false) (unrank c d i) (unrank c (d+i) j) (z-a)
    v.shift a
termination_by k => k
decreasing_by all_goals omega

def localD (c d i j : ℕ) : ℕ → Span Shape :=
  if paired c d i j then Span.triD (half c d i) (.node true) (unrank c d i)
  else Span.rectD (capacity c (d+i) j) (.node false) (unrank c d i) (unrank c (d+i) j)

abbrev Coded (c d k : ℕ) (a : Span Shape) :=
  a.Good (unrank c d k) (capacity c d k)

variable {c d i j : ℕ} {a b : Span Shape}

theorem combine (h : a.Good (localD c d i j) (block c d i j)) :
    Coded c d (i+j+1) (a.shift (offset c d (i+j) i)) := by
  have u := (offset_mono c d (i+j) (show i+1 ≤ i+j+1 by omega)).trans (capacity_split c d (i+j))
  have e : offset c d (i+j) (i+1) = offset c d (i+j) i + block c d i j := by
    unfold offset; rw [sum_range_succ,Nat.add_sub_cancel_left]
  rw [e] at u
  have l := h.fit
  refine ⟨h.pos,by simp only [Span.shift]; omega,?_⟩
  intro x hx
  simp only [Span.Inside,Span.shift] at hx
  have t := choose_eq (c:=c) (d:=d) (k:=i+j) (i:=i) (z:=x) (by omega) (by omega)
    (by rw [Nat.add_sub_cancel_left]; omega)
  have y := h.correct (x-offset c d (i+j) i) (by unfold Span.Inside; omega)
  unfold localD at y
  rw [unrank]
  simp only [t,Nat.add_sub_cancel_left]
  split_ifs at * <;> rw [y]

theorem ordinary (h : j ≤ i) (p : ¬paired c d i j) (l : Coded c d i a)
    (r : Coded c (d+i) j b) :
    ∃ v,Coded c d (i+j+1) v ∧ v.width=a.width*b.width ∧ v.obj=.node false a.obj b.obj := by
  refine ⟨_,combine (i:=i) (j:=j) (a:=Span.rect (capacity c (d+i) j) (.node false) a b) ?_,rfl,rfl⟩
  rw [block,ite_eq_right (by omega),ite_eq_right p,localD,ite_eq_right p]
  exact l.rect r _

theorem together (hd : 3 ≤ d) (p : paired c d i i) (l : Coded c d i a)
    (r : Coded c d i b) (o : b.start ≤ a.start) (w : a.width ≤ 2*half c d i) :
    ∃ v,Coded c d (i+i+1) v ∧ v.width=a.width*b.width ∧ v.obj=.node true a.obj b.obj := by
  refine ⟨_,combine (i:=i) (j:=i) (a:=Span.tri (half c d i) (.node true) a b) ?_,rfl,rfl⟩
  rw [block,ite_eq_right (by omega),ite_eq_left p,localD,ite_eq_left p]
  have t := l.tri r (Shape.node true) o w
  exact ⟨t.pos,t.fit.trans (room hd p),t.correct⟩

#print axioms ordinary
#print axioms together
end BinaryBound
