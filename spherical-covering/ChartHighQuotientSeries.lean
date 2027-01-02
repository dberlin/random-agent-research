module

public import ChartHighQuotientBall
public import ChartFixed

@[expose] public section
namespace SphericalCovering.ChartHighQuotient
open Polynomial ChartQuotient ChartGaussian.Moments.Mass.Taylor ChartConcentration
open JetBall (zero one has_zero has_one)

/-! The two endpoint means are evaluated once. The degree-21 binomial
recursion carries the power of the same quadratic along with the sum. -/

def join (a b : JetBall) : JetBall := ⟨a.mid,a.err+b.err+(b.mid-a.mid).natAbs⟩

lemma join_at {a b : JetBall} {x y z : ℝ} (ha : a.Has x) (hb : b.Has y)
    (hl : x ≤ z) (hu : z ≤ y) : (join a b).Has z := by
  have h₁ := mul_le_mul_of_nonneg_left hl JetBall.pos.le
  have h₂ := mul_le_mul_of_nonneg_left hu JetBall.pos.le
  simp only [JetBall.Has,join,abs_le,Nat.cast_add,Nat.cast_natAbs,Int.cast_abs,Int.cast_sub] at ha hb ⊢
  constructor
  · linarith only [ha.1,h₁,Nat.cast_nonneg (α := ℝ) b.err,abs_nonneg ((b.mid:ℝ)-a.mid)]
  · linarith only [hb.2,h₂,Nat.cast_nonneg (α := ℝ) a.err,le_abs_self ((b.mid:ℝ)-a.mid)]

def lift (B : FixedBox) := join (JetBall.fraction B.lo ChartFixed.unit) (JetBall.fraction B.hi ChartFixed.unit)

lemma lift_at {B : FixedBox} {x : ℝ} (h : (ChartFixed.box B).Contains x) : (lift B).Has x := by
  have e (i : ℤ) : (JetBall.fraction i ChartFixed.unit).Has ((i:ℝ)/FixedBox.S) := by
    have hu : (ChartFixed.unit:ℝ) = FixedBox.S := by norm_num [ChartFixed.unit,FixedBox.S]
    rw [← hu]; exact JetBall.has_fraction _ (by decide)
  exact join_at (e B.lo) (e B.hi) h.1 h.2

def pow (a : JetBall) : ℕ → JetBall
  | 0 => one
  | k+1 => (pow a k).mul a

lemma pow_at {a : JetBall} {x : ℝ} (h : a.Has x) (k : ℕ) : (pow a k).Has (x^k) := by
  induction k with
  | zero => rw [pow_zero]; exact has_one
  | succ k ih => rw [pow_succ]; exact ih.mul h

structure Expansion where
  coeff : JetBall
  power : Tape
  sum : Tape

def expand (p : JetBall) (U : Tape) : ℕ → Expansion
  | 0 => ⟨one,[one],[one]⟩
  | k+1 =>
    let prev := expand p U k
    let c := (prev.coeff.mul (p.add (one.times k).neg)).byNat (k+1)
    let t := mul U prev.power
    ⟨c,t,plus prev.sum (times c t)⟩

lemma expand_at {a : JetBall} {p : ℝ} {U : Tape} {Q : ℝ[X]} (ha : a.Has p) (ht : Tracks U Q) (k : ℕ) :
    (expand a U k).coeff.Has (ChartSeries.bin p k) ∧ Tracks (expand a U k).power (Q^k) ∧
    Tracks (expand a U k).sum ((ChartSeries.trunc p k).comp Q) := by
  induction k with
  | zero =>
    rw [expand,ChartSeries.bin,ChartSeries.trunc,pow_zero,one_comp]
    exact ⟨has_one,by simpa using const has_one,by simpa using const has_one⟩
  | succ k ih =>
    have hk : (one.times k).Has k := by simpa using has_one.times k
    have hc := (ih.1.mul (minus ha hk)).byNat (Nat.succ_pos k)
    rw [Nat.cast_succ] at hc
    have hc' : ((expand a U k).coeff.mul (a.add (one.times k).neg)).byNat (k+1) |>.Has
        (ChartSeries.bin p (k+1)) := by rw [ChartSeries.bin]; exact hc
    have hw := ht.mul ih.2.1
    rw [← pow_succ'] at hw
    rw [expand,ChartSeries.trunc,add_comp,mul_comp,C_comp,pow_comp,X_comp]
    exact ⟨hc',hw,ih.2.2.add (hw.times hc')⟩

def lin (c v : ℚ) := -2*c*v/(1-c^2)
def quad (c v : ℚ) := -v^2/(1-c^2)
def input (c v : ℚ) : Tape := [zero,rat (lin c v),rat (quad c v)]
def size (c v : ℚ) := (absBall (rat (lin c v))).add (absBall (rat (quad c v)))

lemma input_at (c v : ℚ) : Tracks (input c v) (ChartSeries.U c v) := by
  have h := shift (Tracks.cons (rat_at (lin c v)) (const (rat_at (quad c v))))
  unfold lin quad at h
  push_cast at h
  unfold ChartSeries.U
  rw [show ∀ x y : ℝ, C x*X + C y*X^2 = X*(C x+X*C y) by intros;ring]
  exact h

lemma size_at (c v : ℚ) : (size c v).Has (ChartSeries.u₁ c v) := by
  have h := (abs_at (rat_at (lin c v))).add (abs_at (rat_at (quad c v)))
  unfold lin quad at h
  push_cast at h
  exact h

def series (c v p : ℚ) := expand (rat p) (input c v) 21

def radius (c v p : ℚ) := ((absBall (series c v p).coeff).times 2).mul (pow (size c v) 21)

lemma series_at (c v p : ℚ) : Tracks (series c v p).sum (ChartSeries.series p c v) :=
  (expand_at (rat_at p) (input_at c v) 21).2.2

lemma radius_at (c v p : ℚ) : (radius c v p).Has (ChartSeries.radius p (ChartSeries.u₁ c v)) := by
  have h := (abs_at (expand_at (rat_at p) (input_at c v) 21).1).times 2
  rw [Nat.cast_ofNat,mul_comm] at h
  exact h.mul (pow_at (size_at c v) 21)

def numerator (m : ℕ) (c v : ℚ) (h : JetBall) : Model :=
  ⟨times h (series c v ((m:ℚ)/2)).sum,(absBall h).mul (radius c v ((m:ℚ)/2))⟩

def denominator (m : ℕ) (c v : ℚ) (h : JetBall) : Model :=
  let f := (h.times m).mul (rat (v/(1-c^2)))
  let t := zero :: integrate 0 (series c v ((m:ℚ)/2-1)).sum
  ⟨plus [one] (times one.neg (times f t)),(absBall f).mul (radius c v ((m:ℚ)/2-1))⟩

private lemma make_num {m : ℕ} {c v p : ℝ} {h e : JetBall} {l : Tape}
    (hh : h.Has (exitH m c)) (hs : Tracks l (ChartSeries.series p c v))
    (he : e.Has (ChartSeries.radius p (ChartSeries.u₁ c v))) (hp : p = (m:ℝ)/2) :
    (Model.mk (times h l) ((absBall h).mul e)).Fits (A m c v) := by
  subst p
  simp only [A,ChartSeries.numerator,map_zero,add_zero]
  exact ⟨hs.times hh,(abs_at hh).mul he⟩

private lemma make_den {m : ℕ} {c v p : ℝ} {h e : JetBall} {l : Tape}
    (hh : h.Has (ChartSeries.scale m c v)) (hs : Tracks l (ChartSeries.series p c v))
    (he : e.Has (ChartSeries.radius p (ChartSeries.u₁ c v))) (hp : p = (m:ℝ)/2-1) :
    (Model.mk (plus [one] (times one.neg (times h (zero :: integrate 0 l))))
      ((absBall h).mul e)).Fits (B m c v) := by
  subst p
  have ho : Tracks [one] 1 := by simpa using const has_one
  simp only [B,ChartSeries.denominator,map_zero,mul_zero,add_zero]
  exact ⟨ho.sub (hs.primitive.times hh),(abs_at hh).mul he⟩

lemma numerator_at {m : ℕ} {c : ℚ} (v : ℚ) {h : JetBall} (hh : h.Has (exitH m c)) :
    (numerator m c v h).Fits (A m c v) :=
  make_num hh (series_at c v ((m:ℚ)/2)) (radius_at c v ((m:ℚ)/2)) (by push_cast; rfl)

lemma denominator_at {m : ℕ} {c : ℚ} (v : ℚ) {h : JetBall} (hh : h.Has (exitH m c)) :
    (denominator m c v h).Fits (B m c v) := by
  have hf := (hh.times m).mul (rat_at (v/(1-c^2)))
  push_cast at hf
  rw [mul_comm (exitH m _),← mul_div_assoc,← ChartSeries.scale] at hf
  exact make_den hf (series_at c v ((m:ℚ)/2-1)) (radius_at c v ((m:ℚ)/2-1)) (by push_cast; rfl)

end SphericalCovering.ChartHighQuotient
