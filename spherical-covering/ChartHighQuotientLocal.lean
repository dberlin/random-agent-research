module

public import ChartHighQuotient101

@[expose] public section
namespace SphericalCovering.ChartHighQuotient
open Polynomial ChartQuotient ChartGaussian.Moments.Mass.Taylor ChartGaussian.TestData

/-! On each quarter write `z = (k + t)/4`, `k ∈ {-3,-1,1,3}`.
The full-cell error radii are retained. Translate only the nominal
polynomials; this takes signed integer multiples and divisions by four. -/

def quarter (k : ℤ) (a : JetBall) : JetBall :=
  let v := (a.times k.natAbs).byNat 4
  if k < 0 then v.neg else v

lemma quarter_at {a : JetBall} {x : ℝ} (ha : a.Has x) (k : ℤ) :
    (quarter k a).Has (k/4*x) := by
  have h := (ha.times k.natAbs).byNat (show 0 < 4 by decide)
  rw [Nat.cast_natAbs,Int.cast_abs,Nat.cast_ofNat] at h
  unfold quarter
  split
  next hk =>
    rw [abs_of_neg (by exact_mod_cast hk : (k:ℝ) < 0)] at h
    rw [show (k:ℝ)/4*x = -(x*(-k)/4) by ring]; exact h.neg
  next hk =>
    rw [abs_of_nonneg (by exact_mod_cast le_of_not_gt hk : 0 ≤ (k:ℝ))] at h
    rw [show (k:ℝ)/4*x = x*k/4 by ring]; exact h

variable {l : Tape} {P : ℝ[X]}

lemma Tracks.quarter (h : Tracks l P) (k : ℤ) :
    Tracks (l.map (quarter k)) (C ((k:ℝ)/4)*P) := by
  induction h with
  | nil => rw [mul_zero]; exact .nil
  | cons ha hl ih =>
    rw [mul_add,← map_mul,mul_left_comm (C _) X]
    exact .cons (quarter_at ha _) ih

def translate (k : ℤ) : Tape → Tape
  | [] => []
  | a :: l =>
    let t := translate k l
    plus (a :: t.map (quarter 1)) (t.map (quarter k))

lemma Tracks.translate (h : Tracks l P) (k : ℤ) :
    Tracks (translate k l) (P.comp (C ((k:ℝ)/4) + C (1/4)*X)) := by
  induction h with
  | nil => rw [zero_comp]; exact .nil
  | @cons a x l P ha hl ih =>
    have t := ih.quarter 1
    rw [Int.cast_one] at t
    rw [ChartHighQuotient.translate,add_comp,C_comp,mul_comp,X_comp]
    have u := (Tracks.cons ha t).add (ih.quarter k)
    rw [add_assoc,add_comm (X * _),mul_left_comm X (C _),← mul_assoc,← add_mul] at u
    exact u

def Model.translate (a : Model) (k : ℤ) : Model := ⟨ChartHighQuotient.translate k a.poly,a.err⟩

noncomputable def localBall (A : Ball) (m r : ℝ) : Ball := ⟨A.localPoly m r,A.err⟩

variable {a b : Model} {A B : Ball} {k : ℤ} {p q m r : ℝ}

lemma Model.Fits.translate (h : a.Fits A) (k : ℤ) :
    (a.translate k).Fits (localBall A ((k:ℝ)/4) (1/4)) := ⟨h.poly.translate k,h.err⟩

lemma lower_local (A : Ball) (m r : ℝ) :
    (localBall A m r).lower (((-1:ℝ)+1)/2) ((1-(-1:ℝ))/2) = A.lower m r := by
  rw [Ball.lower,Model.local_full]; rfl

lemma residual_local (A B : Ball) (q m r : ℝ) :
    ((localBall A m r).residual (localBall B m r) q).upperAbs (((-1:ℝ)+1)/2) ((1-(-1:ℝ))/2) =
    (A.residual B q).upperAbs m r := by
  rw [Ball.upperAbs,Model.local_full]
  simp only [localBall,Ball.residual,Ball.upperAbs,Ball.localPoly,sub_comp,mul_comp,C_comp]

def Pair.localTest (a : Pair) (k : ℤ) (q l u : ℚ) :=
  ChartHighQuotient.check (a.num.translate k) (a.den.translate k) (rat q) (rat l) (rat u)

lemma Pair.Fits.localChecks {a : Pair} {R : Ratio} {I : Enclosure} (h : a.Fits R)
    {x y : ℝ} (k : ℤ) (q l u : ℚ) (hl : (l:ℝ) = I.lo) (hu : (u:ℝ) = I.hi)
    (hm : (x+y)/2 = (k:ℝ)/4) (hr : (y-x)/2 = 1/4) (e : a.localTest k q l u = true) :
    R.Checks I x y := by
  simp only [Pair.localTest,ChartHighQuotient.check,Bool.and_eq_true,decide_eq_true_eq] at e
  have d := (h.den.translate k).lower
  rw [lower_local] at d
  have hp : 0 < (a.den.translate k).lower.span.lo :=
    div_pos (sub_pos.mpr (by exact_mod_cast e.1.1)) JetBall.pos
  have hd := hp.trans_le (JetBall.has_iff.mp d).1
  have t := ((h.num.translate k).residual (h.den.translate k) (rat_at q)).upper
  rw [residual_local] at t
  apply Ratio.Checks.leaf (q := (q:ℝ))
  constructor
  · rw [hm,hr]; exact hd
  · rw [hm,hr,min_mul_of_nonneg _ _ hd.le,← hl,← hu]
    exact le_min (le_at t ((minus (rat_at q) (rat_at l)).mul d) e.1.2)
      (le_at t ((minus (rat_at u) (rat_at q)).mul d) e.2)

end SphericalCovering.ChartHighQuotient
