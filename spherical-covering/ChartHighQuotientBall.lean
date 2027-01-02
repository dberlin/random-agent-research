module

public import ChartHighQuotientPoly

@[expose] public section
namespace SphericalCovering.ChartHighQuotient
open Polynomial ChartQuotient ChartGaussian.Moments.Mass.Taylor ChartGaussian.TestData
open JetBall (zero one has_zero has_one)

structure Model where
  poly : Tape
  err : JetBall

structure Model.Fits (a : Model) (A : Ball) : Prop where
  poly : Tracks a.poly A.poly
  err : a.err.Has A.err

variable {a b : Model} {A B : Ball} {u v c : JetBall} {x y q : ℝ}

def rat (r : ℚ) := JetBall.fraction r.num r.den

lemma rat_at (r : ℚ) : (rat r).Has (r:ℝ) := by
  rw [Rat.cast_def]; exact JetBall.has_fraction _ r.den_pos

lemma minus (h : u.Has x) (k : v.Has y) : (u.add v.neg).Has (x-y) := by
  rw [sub_eq_add_neg]; exact h.add k.neg

namespace Model

def scalar (u : JetBall) : Model := ⟨[u],zero⟩
def affine (u v : JetBall) : Model := ⟨[u,v],zero⟩
def add (a b : Model) : Model := ⟨plus a.poly b.poly,a.err.add b.err⟩
def sub (a b : Model) : Model := ⟨plus a.poly (times one.neg b.poly),a.err.add b.err⟩
def mul (a b : Model) : Model :=
  ⟨ChartHighQuotient.mul a.poly b.poly,((a.err.mul (mass b.poly)).add
    ((mass a.poly).mul b.err)).add (a.err.mul b.err)⟩
def residual (a b : Model) (c : JetBall) : Model :=
  ⟨plus a.poly (times one.neg (times c b.poly)),a.err.add ((absBall c).mul b.err)⟩

lemma scalar_at (h : u.Has x) : (scalar u).Fits (Ball.scalar x) := ⟨const h,has_zero⟩
lemma affine_at (h : u.Has x) (k : v.Has y) : (affine u v).Fits (Ball.affine x y) := by
  refine ⟨?_,has_zero⟩
  change Tracks [u,v] (C x+C y*X)
  rw [mul_comm]; exact .cons h (const k)

lemma Fits.add (h : a.Fits A) (k : b.Fits B) : (a.add b).Fits (A.add B) :=
  ⟨h.poly.add k.poly,h.err.add k.err⟩
lemma Fits.sub (h : a.Fits A) (k : b.Fits B) : (a.sub b).Fits (A.sub B) :=
  ⟨h.poly.sub k.poly,h.err.add k.err⟩
lemma Fits.mul (h : a.Fits A) (k : b.Fits B) : (a.mul b).Fits (A.mul B) :=
  ⟨h.poly.mul k.poly,((h.err.mul k.poly.mass).add (h.poly.mass.mul k.err)).add (h.err.mul k.err)⟩
lemma Fits.residual (h : a.Fits A) (k : b.Fits B) (hc : c.Has q) :
    (a.residual b c).Fits (A.residual B q) :=
  ⟨h.poly.sub (k.poly.times hc),h.err.add ((abs_at hc).mul k.err)⟩

def lower (a : Model) := (a.poly.headD zero).add (mass a.poly.tail).neg |>.add a.err.neg
def upper (a : Model) := (mass a.poly).add a.err

lemma local_full (A : Ball) : A.localPoly (((-1:ℝ)+1)/2) ((1-(-1:ℝ))/2) = A.poly := by
  norm_num [Ball.localPoly]

lemma Fits.lower (h : a.Fits A) : a.lower.Has (A.lower (((-1:ℝ)+1)/2) ((1-(-1:ℝ))/2)) := by
  rw [Ball.lower,local_full]
  apply minus _ h.err
  generalize hp : a.poly = l
  have t := h.poly
  rw [hp] at t
  generalize A.poly = P at t ⊢
  cases t with
  | nil =>
    simp only [coeff_zero,map_zero,sub_zero,weight_zero]
    simpa [mass,List.headD] using minus has_zero has_zero
  | @cons u x xs P hx ht =>
    simp only [coeff_add,coeff_C_zero,coeff_X_mul_zero,add_zero,add_sub_cancel_left]
    have he : weight (X*P) = weight P := by simpa using weight_cons 0 P
    rw [he]; exact minus hx ht.mass

lemma Fits.upper (h : a.Fits A) : a.upper.Has (A.upperAbs (((-1:ℝ)+1)/2) ((1-(-1:ℝ))/2)) := by
  rw [Ball.upperAbs,local_full]; exact h.poly.mass.add h.err

end Model

def le (u v : JetBall) := decide (u.mid+u.err ≤ v.mid-v.err)

lemma le_at (h : u.Has x) (k : v.Has y) (e : le u v = true) : x ≤ y := by
  unfold le at e
  have f : (u.mid:ℝ)+u.err ≤ v.mid-v.err := by exact_mod_cast of_decide_eq_true e
  exact (JetBall.has_iff.mp h).2.trans ((div_le_div_of_nonneg_right f JetBall.pos.le).trans
    (JetBall.has_iff.mp k).1)

def check (a b : Model) (c u v : JetBall) :=
  let D := b.lower
  let E := (a.residual b c).upper
  decide ((D.err:ℤ) < D.mid) && le E ((c.add u.neg).mul D) && le E ((v.add c.neg).mul D)

lemma checks {I : Enclosure} (ha : a.Fits A) (hb : b.Fits B) (hc : c.Has q)
    (hu : u.Has I.lo) (hv : v.Has I.hi) (e : check a b c u v = true) :
    (Ratio.mk A B).Checks I (-1) 1 := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at e
  have hp : 0 < b.lower.span.lo := div_pos (sub_pos.mpr (by exact_mod_cast e.1.1)) JetBall.pos
  have hd := hp.trans_le (JetBall.has_iff.mp hb.lower).1
  have he := (ha.residual hb hc).upper
  apply Ratio.Checks.leaf (q := q)
  refine ⟨hd,?_⟩
  rw [min_mul_of_nonneg _ _ hd.le]
  exact le_min (le_at he ((minus hc hu).mul hb.lower) e.1.2)
    (le_at he ((minus hv hc).mul hb.lower) e.2)

end SphericalCovering.ChartHighQuotient
