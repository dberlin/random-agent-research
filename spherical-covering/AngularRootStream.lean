module

public import AngularRootRecurrence
public import ChartJetBall

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Expansion
open ChartGaussian.Moments.Mass.Taylor
open ChartGaussian.Moments.Mass.Taylor.JetBall

/- A bounded prefix followed by one enclosure for every omitted power.
Truncating a series never requires evaluating its omitted coefficients. -/
structure Stream where
  data : List JetBall
  tail : JetBall

namespace Stream

def get (a : Stream) (i : ℕ) := a.data[i]?.getD a.tail

def Has (a : Stream) (p : Column) := ∀ i, (a.get i).Has (p i)

def cons (x : JetBall) (a : Stream) : Stream := ⟨x::a.data,a.tail⟩

def constant (x : JetBall) : Stream := ⟨[],x⟩

def neg (a : Stream) : Stream := ⟨a.data.map JetBall.neg,a.tail.neg⟩

def mul (x : JetBall) (a : Stream) : Stream := ⟨a.data.map x.mul,x.mul a.tail⟩

def combine (x y : JetBall) : List JetBall → List JetBall → List JetBall
  | [], bs => bs.map x.add
  | a::as, [] => (a::as).map (·.add y)
  | a::as, b::bs => a.add b :: combine x y as bs

def add (a b : Stream) : Stream := ⟨combine a.tail b.tail a.data b.data,a.tail.add b.tail⟩

def pad (s : ℕ) (a : Stream) : Stream := ⟨List.replicate s JetBall.zero ++ a.data,a.tail⟩

private lemma map_get (p : List JetBall) (i : ℕ) (x : JetBall) (f : JetBall → JetBall) :
    (p.map f)[i]?.getD (f x) = f (p[i]?.getD x) := by
  rw [List.getElem?_map]; cases p[i]? <;> rfl

private lemma combine_get (x y : JetBall) (as bs : List JetBall) (i : ℕ) :
    (combine x y as bs)[i]?.getD (x.add y) = (as[i]?.getD x).add (bs[i]?.getD y) := by
  induction as generalizing bs i with
  | nil => rw [combine]; exact map_get bs i y x.add
  | cons a as ih =>
    cases bs with
    | nil => rw [combine]; exact map_get (a::as) i x (·.add y)
    | cons b bs => cases i with
      | zero => rfl
      | succ i => exact ih bs i

variable {a b : Stream} {p q : Column} {u : JetBall} {v : ℝ}

lemma Has.neg (h : a.Has p) : a.neg.Has (fun i => -p i) := by
  intro i; simp only [get,Stream.neg,map_get]; exact (h i).neg

lemma Has.mul (h : a.Has p) (hu : u.Has v) : (a.mul u).Has (fun i => v*p i) := by
  intro i; simp only [get,Stream.mul,map_get]; exact hu.mul (h i)

lemma Has.add (h : a.Has p) (k : b.Has q) : (a.add b).Has (fun i => p i+q i) := by
  intro i; simp only [get,Stream.add,combine_get]; exact (h i).add (k i)

lemma Has.pad (h : a.Has p) (s : ℕ) :
    (a.pad s).Has (fun i => if s ≤ i then p (i-s) else 0) := by
  intro i
  simp only [get,Stream.pad,List.getElem?_append,List.length_replicate]
  by_cases hi : s ≤ i
  · simpa only [not_lt.mpr hi,↓reduceIte,hi] using (show (a.data[i-s]?.getD a.tail).Has (p (i-s)) from h _)
  · simp [not_le.mp hi,hi,has_zero]

/-- The coefficient at index l+2 from the same-parity term at l. -/
def advance (d j l : ℕ) (x : JetBall) := (x.times (numerator d j l)).byNat (divisor l)

lemma advance_has {d j l : ℕ} (h : Follows d j p) (hu : u.Has (p l)) :
    (advance d j l u).Has (p (l+2)) := by
  rw [h,ratio46,div_mul_eq_mul_div,mul_comm (numerator d j l:ℝ)]
  exact (hu.times _).byNat (divisor_pos l)

def cap (x y : JetBall) : JetBall := ⟨0,max (x.mid.natAbs+x.err) (y.mid.natAbs+y.err)⟩

def run (d j : ℕ) : ℕ → ℕ → JetBall → JetBall → Stream
  | 0, _, x, y => constant (cap x y)
  | m+1, l, x, y => cons x (run d j m (l+1) y (advance d j l x))

private lemma bound (h : u.Has v) : |(JetBall.scale:ℝ)*v| ≤ ((u.mid.natAbs+u.err:ℕ):ℝ) := by
  rw [Nat.cast_add,Nat.cast_natAbs,Int.cast_abs]
  have hl := abs_add_le (u.mid:ℝ) ((JetBall.scale:ℝ)*v-u.mid)
  rw [add_sub_cancel] at hl
  exact hl.trans (add_le_add le_rfl h)

private lemma run_has {d j : ℕ} (hd : d ≤ 32) (hj : j ≤ 32) (h : Follows d j p)
    (m l : ℕ) (hl : l+m = 128) (x y : JetBall) (hx : x.Has (p l)) (hy : y.Has (p (l+1))) :
    (run d j m l x y).Has (fun i => p (l+i)) := by
  induction m generalizing l x y with
  | zero =>
    simp only [Nat.add_zero] at hl
    subst l
    have g : Follows d j (fun i => (JetBall.scale:ℝ)*p i) := by
      intro i; simp only [h i]; ring
    intro i
    change |(JetBall.scale:ℝ)*p (128+i)-((0:ℤ):ℝ)| ≤ ((max (x.mid.natAbs+x.err) (y.mid.natAbs+y.err):ℕ):ℝ)
    rw [Int.cast_zero,sub_zero,Nat.cast_max]
    exact g.tail hd hj ((bound hx).trans (le_max_left _ _)) ((bound hy).trans (le_max_right _ _))
      (Nat.le_add_right _ _)
  | succ m ih =>
    intro i
    cases i with
    | zero => exact hx
    | succ i =>
      have r := ih (l+1) (by omega) y (advance d j l x) hy (advance_has h hx) i
      simp only [show l+1+i = l+(i+1) by omega] at r
      exact r

private lemma run_zero (d j k l i : ℕ) (a b : JetBall) (hi : k ≤ i) :
    ((run d j k l a b).get i).mid = 0 := by
  induction k generalizing i l a b with
  | zero => simp [run,constant,cap,get]
  | succ k ih =>
    cases i with
    | zero => omega
    | succ i => exact ih (l+1) i b (advance d j l a) (by omega)

lemma column_has {d j : ℕ} (hd : d ≤ 32) (hj : j ≤ 32) (h : Follows d j p)
    (x y : JetBall) (hx : x.Has (p 0)) (hy : y.Has (p 1)) (s m : ℕ) (hm : 128 ≤ m) :
    ((run d j 128 0 x y).pad s).Has (shift s m p) := by
  have r : (run d j 128 0 x y).Has p := by simpa using run_has hd hj h 128 0 rfl x y hx hy
  intro i
  rw [shift]
  by_cases hs : s ≤ i
  · by_cases hi : i < s+m
    · simpa only [hs,hi,↓reduceIte,and_self] using r.pad s i
    rw [ite_eq_right (by omega)]
    have e : (((run d j 128 0 x y).pad s).get i).mid = 0 := by
      simp only [get,pad,List.getElem?_append,List.length_replicate,not_lt.mpr hs,↓reduceIte]
      exact run_zero d j 128 0 (i-s) x y (by omega)
    rw [JetBall.Has,e,Int.cast_zero,mul_zero,sub_zero,abs_zero]
    exact Nat.cast_nonneg _
  · simpa [hs] using r.pad s i

end Stream
end SphericalCovering.AngularLoss.AngularRoot.Cell.Expansion
