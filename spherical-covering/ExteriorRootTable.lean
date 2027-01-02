module

public import ExteriorRoots

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.Roots
open Axis.Certificate SignedTangent Real Set
open SphericalCovering.AxisPolynomial SphericalCovering.AxisPolynomial.P
open scoped Classical

/-! Each strip is mapped from the nonnegative quadrant by
`t = (l+r*u)/(1000*(1+u))` and `n = 41*(1+y)`. Both endpoint tests and
the seven center tests are checked by integer coefficient signs. -/
namespace Table

structure Row where
  l : ℤ
  r : ℤ
  root : ℤ
  top : ℤ
  beta : ℤ
  slope : ℤ
  curvature : ℤ
  left : ℤ
  right : ℤ
  lo : ℤ
  hi : ℤ

def row : Strip → Row
  | .first => ⟨0,630,790,900,650,620,250,760,910,1000000,2002225⟩
  | .second => ⟨600,1420,830,960,610,450,750,830,960,1988100,4000000⟩
  | .third => ⟨1373,1980,870,960,550,260,1400,916,945,4000000,6002500⟩

structure Chart where
  U : P
  V : P

def point (x : ℤ) : Chart := ⟨c x,c 1000⟩
def strip (r : Row) : Chart := ⟨c r.l+c r.r*X,c 1000*(c 1+X)⟩

def Chart.hom (k : Chart) (f : Form) : P :=
  let v := k.V
  let u := k.U
  let v₂ := v*v
  let v₃ := v*v₂
  let v₄ := v*v₃
  line f.a*(v*v₄)+u*(line f.b*v₄+u*(line f.c*v₃+u*(line f.d*v₂+
    u*(line f.e*v+u*line f.f))))

def Chart.w (k : Chart) := dim*k.V*k.V-k.U*k.U
def Chart.z (k : Chart) (p : Pair) := k.w*k.hom p.num
def Chart.m (k : Chart) (p : Pair) := (dim-c 1)*k.U*k.V*k.hom p.den
def Chart.A (k : Chart) (p : Pair) := k.m p+k.z p
def Chart.D (k : Chart) (q : Pair) := k.U*k.V*k.hom q.den+k.z q
def Chart.B (k : Chart) (q : Pair) := k.m q+k.D q
def Chart.J (k : Chart) (q : Pair) := dim*k.V*k.V*k.V*k.hom q.den-k.U*k.D q
def Chart.T (k : Chart) (p q : Pair) :=
  dim*(dim-c 1)*k.V*k.V*k.V*k.V*k.hom p.den*k.hom q.den-k.A p*k.D q

def sq (x : P) := x*x

def endpoints (r : Row) : List P :=
  [c r.lo*(point r.l).D lowQ - c 1000000*(point r.l).B lowQ,
   c 1000000*(point r.r).B highQ - c (r.hi+1)*(point r.r).D highQ]

def tests (r : Row) : List P :=
  let k := strip r
  let l := k.hom lowP.den
  let h := k.hom highP.den
  let f := k.hom lowQ.den
  let g := k.hom highQ.den
  let v := k.V
  let v₄ := sq (sq v)
  [c 1000000*k.B lowQ*k.D lowQ - sq (c r.left)*sq dim*v₄*sq f,
   sq (c r.right)*sq dim*v₄*sq g - c 1000000*k.B highQ*k.D highQ,
   c 1000000*sq (k.A lowP)*k.D lowQ*g - sq (c r.root)*sq (dim-c 1)*k.B highQ*v₄*sq l*f,
   sq (c r.top)*sq (dim-c 1)*k.B lowQ*v₄*sq h*g - c 1000000*sq (k.A highP)*k.D highQ*f,
   sq (c 995)*sq (k.D lowQ)*k.D lowQ*g*sq v - sq (c r.beta)*k.B highQ*sq (k.J lowQ)*f,
   c r.slope*k.B lowQ*k.z lowP - c 1000*k.T lowP lowQ,
   c 995*k.A lowP*k.T highP highQ*f - c r.curvature*(dim-c 1)*k.z highP*k.J lowQ*l*g*v]

set_option maxHeartbeats 5000000 in
lemma checked (s : Strip) : (endpoints (row s)).all P.ok ∧ (tests (row s)).all P.ok := by
  cases s <;> decide +kernel

noncomputable section
variable {n t u v y : ℝ} {k : Chart} {s : Strip}

lemma spec (s : Strip) :
    let j := row s
    0 ≤ (j.l:ℝ)/1000 ∧ (j.l:ℝ)/1000 < j.r/1000 ∧ (j.r:ℝ)/1000 ≤ 2.1 ∧
    s.b.lo = (j.lo:ℝ)/1000000 ∧ s.b.hi = (j.hi:ℝ)/1000000 ∧
    (Slope.row s).left = (j.left:ℝ)/1000 ∧ (Slope.row s).right = (j.right:ℝ)/1000 ∧
    s.b.root = (j.root:ℝ)/1000 ∧ ceiling s = (j.top:ℝ)/1000 ∧
    s.b.beta = (j.beta:ℝ)/1000 ∧ s.b.slope = (j.slope:ℝ)/1000 ∧
    s.b.curvature = (j.curvature:ℝ)/1000 := by
  cases s <;> norm_num [row,Strip.b,Slope.row,ceiling]

structure Window (k : Chart) (n t u v y : ℝ) : Prop where
  ht : 0 ≤ t
  hu : 0 ≤ u
  hv : 0 < v
  hy : 0 ≤ y
  U : k.U.eval u y = t*v
  V : k.V.eval u y = v
  N : dim.eval u y = n

namespace Window
variable (h : Window k n t u v y)
include h

lemma hom (f : Form) : (k.hom f).eval u y = f.poly.eval t y*v^5 := by
  simp only [Chart.hom,Form.poly,line,eval_add,eval_mul,eval_Y,eval_X,eval_c,h.U,h.V]
  ring

lemma pos (p : Pair) (hp : 0 < p.den.a.1) : 0 < (k.hom p.den).eval u y := by
  rw [h.hom]
  exact mul_pos (p.den.pos hp h.ht h.hy) (pow_pos h.hv _)

lemma Z (p : Pair) (hp : 0 < p.den.a.1) : (k.z p).eval u y =
    rad n t*p.atX y t*v^2*(k.hom p.den).eval u y := by
  simp only [Chart.z,Chart.w,eval_mul,eval_sub,h.U,h.V,h.N,h.hom,Pair.atX,rad]
  have := p.den.pos hp h.ht h.hy
  field_simp

lemma M (p : Pair) : (k.m p).eval u y = (n-1)*t*v^2*(k.hom p.den).eval u y := by
  simp only [Chart.m,eval_mul,eval_sub,eval_c,Int.cast_one,h.U,h.V,h.N]
  ring

lemma A (p : Pair) (hp : 0 < p.den.a.1) : (k.A p).eval u y =
    a n t (p.atX y t)*v^2*(k.hom p.den).eval u y := by
  rw [Chart.A,eval_add,h.M,h.Z p hp,a]
  ring

lemma D (p : Pair) (hp : 0 < p.den.a.1) : (k.D p).eval u y =
    d n t (p.atX y t)*v^2*(k.hom p.den).eval u y := by
  simp only [Chart.D,eval_add,h.Z p hp,eval_mul,h.U,h.V,d]
  ring

lemma B (p : Pair) (hp : 0 < p.den.a.1) : (k.B p).eval u y =
    b n t (p.atX y t)*v^2*(k.hom p.den).eval u y := by
  rw [Chart.B,eval_add,h.M,h.D p hp,b]
  ring

lemma J (p : Pair) (hp : 0 < p.den.a.1) : (k.J p).eval u y =
    (n-t*d n t (p.atX y t))*v^3*(k.hom p.den).eval u y := by
  simp only [Chart.J,eval_sub,eval_mul,h.U,h.V,h.N,h.D p hp]
  ring

lemma T (p q : Pair) (hp : 0 < p.den.a.1) (hq : 0 < q.den.a.1) :
    (k.T p q).eval u y = (n*(n-1)-a n t (p.atX y t)*d n t (q.atX y t))*v^4*
      (k.hom p.den).eval u y*(k.hom q.den).eval u y := by
  simp only [Chart.T,eval_sub,eval_mul,h.N,h.V,h.A p hp,h.D q hq,eval_c,Int.cast_one]
  ring

end Window

private def holds (u y : ℝ) (l : List P) := ∀ p ∈ l, 0 ≤ p.eval u y

private lemma cons (u y : ℝ) (p : P) (l : List P) :
    holds u y (p::l) ↔ 0 ≤ p.eval u y ∧ holds u y l := by simp [holds]

private lemma valid {l : List P} (h : l.all P.ok) (hu : 0 ≤ u) (hy : 0 ≤ y) : holds u y l :=
  fun p hp => P.nonneg _ (List.all_eq_true.mp h p hp) hu hy

private lemma fixed {i : ℤ} (hi : 0 ≤ (i:ℝ)/1000) (hy : 0 ≤ y) (he : n = 41*(1+y)) :
    Window (point i) n (i/1000) 0 1000 y :=
  ⟨hi,le_rfl,by norm_num,hy,by norm_num [point],by norm_num [point],by simp [dim,he]⟩

lemma endpoint_bounds (s : Strip) (hy : 0 ≤ y) (he : n = 41*(1+y)) :
    let l := ((row s).l:ℝ)/1000
    let r := ((row s).r:ℝ)/1000
    b n l (lowQ.atX y l) ≤ s.b.lo*d n l (lowQ.atX y l) ∧
    (s.b.hi+0.000001)*d n r (highQ.atX y r) ≤ b n r (highQ.atX y r) := by
  obtain ⟨hl,hlr,_,hlo,hhi,_⟩ := spec s
  have wl := fixed hl hy he
  have wr := fixed (hl.trans hlr.le) hy he
  have hc := valid (checked s).1 (u := 0) le_rfl hy
  simp only [endpoints,cons,eval_sub,eval_mul,eval_c,Int.cast_add,Int.cast_one,Int.cast_ofNat,
    wl.D lowQ (by decide),wl.B lowQ (by decide),wr.D highQ (by decide),wr.B highQ (by decide)] at hc
  dsimp only
  rw [hlo,hhi]
  constructor
  · apply le_of_mul_le_mul_right _ (wl.pos lowQ (by decide))
    linarith only [hc.1]
  apply le_of_mul_le_mul_right _ (wr.pos highQ (by decide))
  linarith only [hc.2.1]

private lemma window (s : Strip) (hy : 0 ≤ y) (he : n = 41*(1+y))
    (ht : t ∈ Ico (((row s).l:ℝ)/1000) (((row s).r:ℝ)/1000)) :
    ∃ u v, Window (strip (row s)) n t u v y := by
  have hl := ht.1
  have hr := ht.2
  let u := (1000*t-(row s).l)/((row s).r-1000*t)
  have hd : 0 < ((row s).r:ℝ)-1000*t := by linarith
  have hu : 0 ≤ u := div_nonneg (by linarith) hd.le
  refine ⟨u,1000*(1+u),(spec s).1.trans hl,hu,by positivity,hy,?_,?_,?_⟩
  · simp only [strip,eval_add,eval_mul,eval_c,eval_X,u]
    field_simp
    ring
  · simp [strip]
  · simp [dim,he]

set_option maxHeartbeats 700000 in
lemma certified (s : Strip) (hy : 0 ≤ y) (he : n = 41*(1+y))
    (ht : t ∈ Ico (((row s).l:ℝ)/1000) (((row s).r:ℝ)/1000)) :
    Checks s n t (lowP.atX y t) (highP.atX y t) (lowQ.atX y t) (highQ.atX y t) := by
  obtain ⟨u,v,h⟩ := window s hy he ht
  obtain ⟨_,_,_,_,_,hl,hr,hroot,htop,hbeta,hslope,hcurv⟩ := spec s
  have hc := valid (checked s).2 h.hu hy
  have lp : 0 < lowP.den.a.1 := by decide
  have lq : 0 < lowQ.den.a.1 := by decide
  have up : 0 < highP.den.a.1 := by decide
  have uq : 0 < highQ.den.a.1 := by decide
  simp only [tests,cons,sq,eval_sub,eval_mul,eval_c,Int.cast_ofNat,Int.cast_one,
    h.N,h.V,h.B lowQ lq,h.B highQ uq,h.D lowQ lq,h.D highQ uq,h.A lowP lp,h.A highP up,
    h.Z lowP lp,h.Z highP up,h.T lowP lowQ lp lq,h.T highP highQ up uq,h.J lowQ lq] at hc
  let L := ((strip (row s)).hom lowP.den).eval u y
  let F := ((strip (row s)).hom lowQ.den).eval u y
  let G := ((strip (row s)).hom highQ.den).eval u y
  let R := ((strip (row s)).hom highP.den).eval u y
  have hL : 0 < L := h.pos _ lp
  have hF : 0 < F := h.pos _ lq
  have hG : 0 < G := h.pos _ uq
  have hR : 0 < R := h.pos _ up
  have hv := h.hv
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,_⟩ := hc
  constructor
  · rw [hl]
    apply le_of_mul_le_mul_right _ (show 0 < v^4*F^2 by positivity)
    unfold F
    linarith only [h₁]
  · rw [hr]
    apply le_of_mul_le_mul_right _ (show 0 < v^4*G^2 by positivity)
    unfold G
    linarith only [h₂]
  · rw [hroot]
    apply le_of_mul_le_mul_right _ (show 0 < v^6*L^2*F*G by positivity)
    unfold L F G
    linarith only [h₃]
  · rw [htop]
    apply le_of_mul_le_mul_right _ (show 0 < v^6*R^2*F*G by positivity)
    unfold R F G
    linarith only [h₄]
  · rw [hbeta]
    apply le_of_mul_le_mul_right _ (show 0 < v^8*F^3*G by positivity)
    unfold F G
    linarith only [h₅]
  · rw [hslope]
    apply le_of_mul_le_mul_right _ (show 0 < v^4*L*F by positivity)
    unfold L F
    linarith only [h₆]
  · rw [hcurv]
    apply le_of_mul_le_mul_right _ (show 0 < v^6*L*R*F*G by positivity)
    unfold L R F G
    linarith only [h₇]

end
end Table

noncomputable section
variable {s : Strip} {n : ℕ} {K t c ε : ℝ}

/-- A closed lower and strict upper endpoint for every strip. -/
theorem bracket (hs : s.Covers n K) (ht : t ∈ band n) (he : SignedTangent.H n t = K*L n t) :
    t ∈ Ico (((Table.row s).l:ℝ)/1000) (((Table.row s).r:ℝ)/1000) := by
  let y := (n:ℝ)/41-1
  have hy : 0 ≤ y := by unfold y; linarith [hs.1]
  have hn : (n:ℝ) = 41*(1+y) := by unfold y; ring
  obtain ⟨hl,hlr,hr,_⟩ := Table.spec s
  obtain ⟨hL,hR⟩ := Table.endpoint_bounds s hy hn
  exact bracket_root hs ht he hy hn hl hlr hr hL hR

/-- Simultaneous root and reference producer for the three low-K strips. -/
theorem result (hs : s.Covers n K) (ht : t ∈ band n) (ht₀ : 0 < t)
    (he : SignedTangent.H n t = K*L n t) : Result s n K t := by
  let y := (n:ℝ)/41-1
  have hy : 0 ≤ y := by unfold y; linarith [hs.1]
  have hn : (n:ℝ) = 41*(1+y) := by unfold y; ring
  exact from_checks hs ht ht₀ he hy hn (Table.certified s hy hn (bracket hs ht he))

end
end SphericalCovering.AngularLoss.Exterior.Roots
