module

public import ExteriorRootTable
import all ExteriorRootTable

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot
open Exterior Exterior.Axis.Certificate Exterior.Roots Exterior.Roots.Table Real Set
open SignedTangent (rad)
open SphericalCovering.AxisPolynomial SphericalCovering.AxisPolynomial.P

/-- The second variable is `y = n/41 - 1`. Unlike the exterior comparison,
the upper cutoff in dimension is essential for the lower beta test. -/
inductive Box where
  | initial | low | high

namespace Box

def ofBand : Band → Box
  | .initial | .calibration => .initial
  | .low => .low
  | .bridge | .high => .high

def lowerY : Box → ℤ | .high => 1 | _ => 0
def upperY : Box → ℤ | .initial => 14 | _ => 9
def right : Box → ℤ | .initial => 2250 | .low => 3300 | .high => 5500
def maxK : Box → ℤ | .initial => 7 | .low => 12 | .high => 30
def maxBeta : Box → ℤ | .initial => 750 | _ => 850
def gamma : Box → ℤ | .low => 990 | _ => 995

def chart (s : Box) : Chart := ⟨c 1910+c s.right*X,c 1000*(c 1+X)⟩

private def bound (s : Box) : List ℤ → ℤ
  | [] => 0
  | a::l => let q := bound s l; a + min (s.lowerY*q) (s.upperY*q)

private def passes (s : Box) (p : P) : Bool := p.coeff.all fun l => decide (0 ≤ s.bound l)

private def endpoints (s : Box) : List P :=
  [c 6*(point 1910).D lowQ - (point 1910).B lowQ,
   c 1000000*(point s.right).B highQ - c (1000000*s.maxK+1)*(point s.right).D highQ]

private def tests (s : Box) : List P :=
  let k := s.chart
  let l := k.hom lowP.den
  let f := k.hom lowQ.den
  let g := k.hom highQ.den
  let v := k.V
  [c 1000000*sq (k.A lowP)*k.D lowQ*g - sq (c 938)*sq (dim-c 1)*k.B highQ*sq (sq v)*sq l*f,
   sq (c s.gamma)*sq (k.D lowQ)*k.D lowQ*g*sq v - sq (c 550)*k.B highQ*sq (k.J lowQ)*f,
   c 160*k.B lowQ*k.z lowP - c 1000*k.T lowP lowQ,
   c 1100*k.D lowQ*k.z lowP - c 1000*k.T lowP lowQ,
   c s.gamma*k.A lowP*k.T highP highQ*f - c 2000*(dim-c 1)*k.z highP*k.J lowQ*l*g*v,
   k.J highQ,
   sq (c s.maxBeta)*k.B lowQ*sq (k.J highQ)*g - c 1000000*sq (k.D highQ)*k.D highQ*f*sq v]

set_option maxHeartbeats 5000000 in
private lemma checked (s : Box) : s.endpoints.all s.passes ∧ s.tests.all s.passes := by
  cases s <;> decide +kernel

noncomputable section
variable {s : Box} {n t u y : ℝ}

private lemma bound_le (hy : y ∈ Icc (s.lowerY:ℝ) s.upperY) (l : List ℤ) :
    (s.bound l : ℝ) ≤ P.row y l := by
  have h₀ : 0 ≤ y := le_trans (by cases s <;> norm_num [lowerY]) hy.1
  induction l with
  | nil => simp [bound,P.row,Dense.eval]
  | cons a l ih =>
    rw [bound,P.row,Dense.eval]
    push_cast
    refine add_le_add_right (le_trans ?_ (mul_le_mul_of_nonneg_left ih h₀)) _
    rcases le_total 0 (s.bound l:ℝ) with h|h
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hy.1 h)
    exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hy.2 h)

private lemma valid {l : List P} (h : l.all s.passes) (hu : 0 ≤ u)
    (hy : y ∈ Icc (s.lowerY:ℝ) s.upperY) : Table.holds u y l := by
  intro p hp
  have hh := List.all_eq_true.mp h p hp
  apply Dense.positive (ok := fun r => decide (0 ≤ s.bound r)) _ hu _ hh
  intro r hr
  exact le_trans (by exact_mod_cast (of_decide_eq_true hr : 0 ≤ s.bound r)) (bound_le hy r)

lemma y_nonneg (hy : y ∈ Icc (s.lowerY:ℝ) s.upperY) : 0 ≤ y :=
  le_trans (by cases s <;> norm_num [lowerY]) hy.1

lemma right_bounds (s : Box) : (1.91:ℝ) < s.right/1000 ∧ (s.right:ℝ)/1000 ≤ 5.5 := by
  cases s <;> norm_num [right]

lemma brackets (hy : y ∈ Icc (s.lowerY:ℝ) s.upperY) (he : n = 41*(1+y)) :
    let r := (s.right:ℝ)/1000
    b n 1.91 (lowQ.atX y 1.91) ≤ 6*d n 1.91 (lowQ.atX y 1.91) ∧
    ((s.maxK:ℝ)+0.000001)*d n r (highQ.atX y r) ≤ b n r (highQ.atX y r) := by
  have wl := Table.fixed (i := 1910) (by norm_num) (y_nonneg hy) he
  have wr := Table.fixed (i := s.right) (by linarith [s.right_bounds.1]) (y_nonneg hy) he
  have hc := valid (checked s).1 (u := 0) le_rfl hy
  simp only [endpoints,Table.cons,eval_sub,eval_mul,eval_c,Int.cast_add,Int.cast_mul,Int.cast_one,
    Int.cast_ofNat,wl.D lowQ (by decide),wl.B lowQ (by decide),wr.D highQ (by decide),
    wr.B highQ (by decide)] at hc
  dsimp only
  constructor
  · rw [show (1.91:ℝ) = 1910/1000 by norm_num]
    apply le_of_mul_le_mul_right _ (wl.pos lowQ (by decide))
    linarith only [hc.1]
  apply le_of_mul_le_mul_right _ (wr.pos highQ (by decide))
  linarith only [hc.2.1]

private lemma window (hy : y ∈ Icc (s.lowerY:ℝ) s.upperY) (he : n = 41*(1+y))
    (ht : t ∈ Ico 1.91 ((s.right:ℝ)/1000)) : ∃ u v, Window s.chart n t u v y := by
  let u := (1000*t-1910)/(s.right-1000*t)
  have hd : 0 < (s.right:ℝ)-1000*t := by linarith [ht.2]
  have hu : 0 ≤ u := div_nonneg (by linarith [ht.1]) hd.le
  refine ⟨u,1000*(1+u),by linarith [ht.1],hu,by positivity,y_nonneg hy,?_,?_,?_⟩
  · simp only [chart,eval_add,eval_mul,eval_c,eval_X,u,Int.cast_ofNat]
    field_simp
    ring
  · simp [chart]
  · simp [dim,he]

structure Signs (s : Box) (n t p P q Q : ℝ) : Prop where
  root : 0.938^2*(n-1)^2*b n t Q ≤ a n t p^2*d n t q
  beta : 0.55^2*b n t Q*(n-t*d n t q)^2 ≤ (s.gamma/1000:ℝ)^2*d n t q^3
  slope : n*(n-1)-a n t p*d n t q ≤ 0.16*b n t q*(rad n t*p)
  cost : n*(n-1)-a n t p*d n t q ≤ 1.1*d n t q*(rad n t*p)
  curvature : 2*(n-1)*(rad n t*P)*(n-t*d n t q) ≤
    (s.gamma/1000:ℝ)*a n t p*(n*(n-1)-a n t P*d n t Q)
  positive : 0 ≤ n-t*d n t Q
  upper : d n t Q^3 ≤ (s.maxBeta/1000:ℝ)^2*b n t q*(n-t*d n t Q)^2

set_option maxHeartbeats 900000 in
theorem certified (hy : y ∈ Icc (s.lowerY:ℝ) s.upperY) (he : n = 41*(1+y))
    (ht : t ∈ Ico 1.91 ((s.right:ℝ)/1000)) :
    Signs s n t (lowP.atX y t) (highP.atX y t) (lowQ.atX y t) (highQ.atX y t) := by
  obtain ⟨u,v,h⟩ := window hy he ht
  have hc := valid (checked s).2 h.hu hy
  have lp : 0 < lowP.den.a.1 := by decide
  have lq : 0 < lowQ.den.a.1 := by decide
  have up : 0 < highP.den.a.1 := by decide
  have uq : 0 < highQ.den.a.1 := by decide
  simp only [tests,Table.cons,Table.sq,eval_sub,eval_mul,eval_c,Int.cast_ofNat,Int.cast_one,
    h.N,h.V,h.B lowQ lq,h.B highQ uq,h.D lowQ lq,h.D highQ uq,h.A lowP lp,
    h.Z lowP lp,h.Z highP up,h.T lowP lowQ lp lq,h.T highP highQ up uq,h.J lowQ lq,h.J highQ uq] at hc
  have hL := h.pos lowP lp
  have hF := h.pos lowQ lq
  have hG := h.pos highQ uq
  have hR := h.pos highP up
  have hv := h.hv
  let L := (s.chart.hom lowP.den).eval u y
  let F := (s.chart.hom lowQ.den).eval u y
  let G := (s.chart.hom highQ.den).eval u y
  let H := (s.chart.hom highP.den).eval u y
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,_⟩ := hc
  constructor
  · apply le_of_mul_le_mul_right _ (show 0 < v^6*L^2*F*G by unfold L F G; positivity)
    unfold L F G
    linarith only [h₁]
  · apply le_of_mul_le_mul_right _ (show 0 < v^8*F^3*G by unfold F G; positivity)
    unfold F G
    linarith only [h₂]
  · apply le_of_mul_le_mul_right _ (show 0 < v^4*L*F by unfold L F; positivity)
    unfold L F
    linarith only [h₃]
  · apply le_of_mul_le_mul_right _ (show 0 < v^4*L*F by unfold L F; positivity)
    unfold L F
    linarith only [h₄]
  · apply le_of_mul_le_mul_right _ (show 0 < v^6*L*H*F*G by unfold L H F G; positivity)
    unfold L H F G
    linarith only [h₅]
  · apply le_of_mul_le_mul_right _ (show 0 < v^3*G by unfold G; positivity)
    unfold G
    linarith only [h₆]
  · apply le_of_mul_le_mul_right _ (show 0 < v^8*G^3*F by unfold G F; positivity)
    unfold G F
    linarith only [h₇]

end
end Box
end SphericalCovering.AngularLoss.AngularRoot
