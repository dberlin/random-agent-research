module

public import ChartJetTypes

@[expose] public section
namespace SphericalCovering.ChartGaussian.Moments.Mass.Taylor.JetBall
open TestData

/-- The two columns are the mass series and the geometric quotient of
its preceding row. Each step consumes one coefficient of that row. -/
abbrev Entry := JetBall × JetBall

def origin : Entry := (zero,zero)

def get (l : List Entry) (i : ℕ) := l[i]?.getD origin

def slope (u : Weights) (k : ℕ) := (u.b.times (2*k+1)).neg.byNat (2*(k+1))

def next (u : Weights) (k : ℕ) (x : Entry) (v : JetBall) : Entry :=
  ((x.1.mul (slope u k)).add (x.2.mul (u.w.neg.byNat (k+1))),
    v.add (x.2.mul u.g.neg))

def stream (u : Weights) (k : ℕ) (x : Entry) (l : List Entry) : ℕ → List Entry
  | 0 => [x]
  | j+1 => x :: stream u (k+1) (next u k x (get l 0).1) l.tail j

/-- Missing entries of the row before the base case are exact zeroes. -/
def run (u : Weights) (J : ℕ) (start : JetBall) (l : List Entry) : List Entry :=
  stream u 0 (start,(get l 0).1) l.tail J

noncomputable def data (l : List Entry) (M : ℕ) : Data :=
  ⟨fun i => (get l i).1.span,fun i => (get l i).2.span,(M:ℝ)/scale⟩

variable {u : Weights} {l : List Entry} {p : Row} {M L J k : ℕ} {start : JetBall}

lemma get_tail (l : List Entry) (i : ℕ) : get l.tail i = get l (i+1) := by
  cases l <;> simp only [get,List.tail_nil,List.tail_cons,List.getElem?_nil,List.getElem?_cons_succ]

lemma stream_head (u : Weights) (k : ℕ) (x : Entry) (l : List Entry) (J : ℕ) :
    get (stream u k x l J) 0 = x := by cases J <;> rfl

lemma stream_succ (u : Weights) (k : ℕ) (x : Entry) (l : List Entry) {i : ℕ} (hi : i < J) :
    get (stream u k x l J) (i+1) =
      next u (k+i) (get (stream u k x l J) i) (get l i).1 := by
  induction J generalizing i k x l with
  | zero => omega
  | succ J ih =>
    cases i with
    | zero => exact stream_head _ _ _ _ _
    | succ i =>
      rw [← get_tail l i,show k+(i+1) = k+1+i by omega]
      simpa only [stream,get,List.getElem?_cons_succ] using
        ih (k+1) (next u k x (get l 0).1) l.tail (by omega : i < J)

lemma run_succ (hk : k < J) : get (run u J start l) (k+1) =
    next u k (get (run u J start l) k) (get l (k+1)).1 := by
  unfold run
  rw [stream_succ _ _ _ _ hk,Nat.zero_add,get_tail]

lemma first_run (u : Weights) (J : ℕ) (s : JetBall) (l : List Entry) :
    get (run u J s l) 0 = (s,(get l 0).1) := stream_head _ _ _ _ _

lemma slope_mem (h : u.Has p) (k : ℕ) :
    (slope u k).Has (-(p.b/2*(2*(k:ℝ)+1))/(k+1)) := by
  have he := (h.b.times (2*k+1)).neg.byNat (by omega : 0 < 2*(k+1))
  push_cast at he
  rw [show -(p.b/2*(2*(k:ℝ)+1))/(k+1) = -(p.b*(2*k+1))/(2*(k+1)) by field_simp]
  exact he

lemma weight_mem (h : u.Has p) (k : ℕ) :
    (u.w.neg.byNat (k+1)).Has (-p.w/((k:ℝ)+1)) := by
  have he := h.w.neg.byNat (Nat.succ_pos k)
  rw [Nat.cast_succ] at he
  exact he

lemma fits_add {v x a : JetBall} {y : ℝ} (ha : a.Has y) :
    Fits v.span 1 x.span y (v.add (x.mul a)).span := by
  have bound {z : ℝ} (h : x.Has z) := h.mul ha
  constructor
  · simp only [Enclosure.lower,zero_le_one,ite_true,mul_one]
    split
    · exact (has_iff.mp (v.lo.add (bound x.lo))).1
    · exact (has_iff.mp (v.lo.add (bound x.hi))).1
  · simp only [Enclosure.lower,show ¬ (0:ℝ) ≤ -1 by norm_num,ite_false,mul_neg,mul_one]
    split <;> rw [← neg_add,neg_neg]
    · exact (has_iff.mp (v.hi.add (bound x.lo))).2
    · exact (has_iff.mp (v.hi.add (bound x.hi))).2

lemma run_check (hp : p.Safe) (hu : u.Has p) (hm : p.Major ((L:ℝ)/scale) ((M:ℝ)/scale))
    (hi : -((M:ℝ)/scale) ≤ start.span.lo ∧ start.span.hi ≤ (M:ℝ)/scale) :
    Check J p (data l L) (data (run u J start l) M) := by
  refine ⟨hp,hm,?_,?_,?_,?_⟩
  · simp only [data,first_run]; exact hi
  · simp only [data,first_run,Covers,le_refl,and_self]
  · intro k hk
    simp only [data,run_succ hk,next]
    exact fits_add hu.g.neg
  · intro k hk
    simp only [data,run_succ hk,next]
    exact fits (slope_mem hu k) (weight_mem hu k)

lemma empty_data : data [] 0 = empty := by
  simp only [data,empty,get,List.getElem?_nil,Option.getD_none,origin,zero,span,Nat.cast_zero,
    Int.cast_zero,sub_zero,add_zero,zero_div]

lemma data_map (l : List Entry) (M i : ℕ) : (data l M).x i =
    ((l.map Prod.fst)[i]?.getD zero).span := by
  simp only [data,get,List.getElem?_map]
  cases l[i]? <;> rfl

end SphericalCovering.ChartGaussian.Moments.Mass.Taylor.JetBall
