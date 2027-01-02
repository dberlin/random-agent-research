module

public import ExteriorRootTable
public import ExteriorC16Coefficients

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.SupportCenter
open Real SignedTangent Axis Axis.Certificate Roots.Table
open SphericalCovering.AxisPolynomial SphericalCovering.AxisPolynomial.P
open scoped Classical

/-! Affine lower supports of the common root in the Chebyshev coordinate.
After clearing denominators, the same lower barriers suffice for both
rates: `a` increases with p and `b/d = 1+(n-1)t/d` decreases with q. -/

private def α : Strip → ℤ
  | .first => 0
  | .second => 615
  | .third => 912

private def β : Strip → ℤ
  | .first => 0
  | .second => 302
  | .third => 230

private def test (s : Strip) : P :=
  let k := strip (Roots.Table.row s)
  c 1000*k.A lowP*k.D lowQ -
    (dim-c 1)*(c (α s)*k.D lowQ + c (β s)*k.B lowQ)*sq k.V*k.hom lowP.den

set_option maxHeartbeats 1500000 in
private lemma checked (s : Strip) : (test s).ok := by
  cases s <;> decide +kernel

noncomputable section

def a : Strip → ℝ
  | .first => 0.79
  | .second => 0.873
  | .third => 0.919

def b : Strip → ℝ
  | .first => 0
  | .second => 0.036
  | .third => 0.014

variable {s : Strip} {n : ℕ} {K t y : ℝ}

private lemma corner (hs : s.Covers n K) (ht : t ∈ band n)
    (he : SignedTangent.H n t = K * SignedTangent.L n t)
    (hy : 0 ≤ y) (hn : (n:ℝ) = 41*(1+y)) :
    ((α s:ℝ)/1000*Roots.d n t (lowQ.atX y t) + (β s:ℝ)/1000*Roots.b n t (lowQ.atX y t))*
      ((n:ℝ)-1) ≤ Roots.a n t (lowP.atX y t)*Roots.d n t (lowQ.atX y t) := by
  let r := Roots.Table.row s
  let k := strip r
  obtain ⟨hl,hr⟩ := Roots.bracket hs ht he
  let u := (1000*t-r.l)/(r.r-1000*t)
  have hd : 0 < (r.r:ℝ)-1000*t := by change t < (r.r:ℝ)/1000 at hr;linarith
  have hu : 0 ≤ u := div_nonneg (by change (r.l:ℝ)/1000 ≤ t at hl;linarith) hd.le
  let v := 1000*(1+u)
  have w : Window k n t u v y := by
    refine ⟨(spec s).1.trans hl,hu,by unfold v;positivity,hy,?_,?_,?_⟩
    · simp only [k,strip,eval_add,eval_mul,eval_c,eval_X,v,u]
      field_simp
      ring
    · simp [k,v,strip]
    · simp [dim,hn]
  have hp : 0 < lowP.den.a.1 := by decide
  have hq : 0 < lowQ.den.a.1 := by decide
  have h := P.nonneg _ (checked s) hu hy
  dsimp only [k,r] at w
  simp only [test,eval_sub,eval_mul,eval_add,eval_c,Int.cast_ofNat,Int.cast_one,Roots.Table.sq,
    w.N,w.V,w.A lowP hp,w.D lowQ hq,w.B lowQ hq] at h
  have hv := w.hv
  have hf := w.pos _ hp
  have hg := w.pos _ hq
  apply le_of_mul_le_mul_right _ (show 0 < v^4*((strip (Roots.Table.row s)).hom lowP.den).eval u y*
    ((strip (Roots.Table.row s)).hom lowQ.den).eval u y by positivity)
  linarith only [h]

private lemma root_formula (hs : s.Covers n K) (ht : t ∈ band n)
    (he : SignedTangent.H n t = K * SignedTangent.L n t) :
    K*Roots.d n t (logRate n n t) = Roots.b n t (logRate n n t) ∧
    tangentRoot n K t * √K * ((n:ℝ)-1) = Roots.a n t (logRate n (n-1) t) := by
  have hp : 0 < (n:ℝ) := by linarith [hs.1]
  have hm : 2 < (n:ℝ) := by linarith [hs.1]
  have hk := zero_lt_one.trans hs.2.1
  have h₃ : 3 < (n:ℝ) := by linarith [hs.1]
  constructor
  · have hb : Roots.b n t (logRate n n t) = n*J n n t/q n n t := by
      rw [← logRate_flux hp hm ht,Roots.b,Roots.d]; ring
    have hd : Roots.d n t (logRate n n t) =
        Roots.b n t (logRate n n t)-((n:ℝ)-1)*t := by rw [Roots.b];ring
    have hf : Roots.b n t (logRate n n t)*SignedTangent.L n t =
        SignedTangent.H n t*Roots.d n t (logRate n n t) := by
      rw [hd,hb,L_formula,SignedTangent.R]
      have := J_pos hp hm ht
      have := q_pos hp hm ht
      field_simp
    rw [he] at hf
    apply mul_right_cancel₀ (L_pos h₃ ht).ne'
    linarith only [hf]
  rw [tangentRoot,mul_right_comm (√K),Real.mul_self_sqrt hk.le,← he,
    Roots.a,logRate_flux hp (by linarith : 2 < (n:ℝ)-1) ht,SignedTangent.H]
  ring

/-- The supporting line in K before passing to the Chebyshev coordinate. -/
private theorem radial (hs : s.Covers n K) (ht : t ∈ band n) (ht₀ : 0 < t)
    (he : SignedTangent.H n t = K * SignedTangent.L n t) :
    (α s:ℝ)/1000 + (β s:ℝ)/1000*K ≤ tangentRoot n K t * √K := by
  let y := (n:ℝ)/41-1
  have hy : 0 ≤ y := by unfold y;linarith [hs.1]
  have hn : (n:ℝ) = 41*(1+y) := by unfold y;ring
  have hn' : 0 < (n:ℝ)-1 := by linarith [hs.1]
  have hr := rad_pos (show 0 < (n:ℝ) by linarith) ht
  have hq : 0 < lowQ.atX y t := div_pos (lowQ.num.pos (by decide) ht₀.le hy)
    (lowQ.den.pos (by decide) ht₀.le hy)
  have hd : 0 < Roots.d n t (lowQ.atX y t) := by unfold Roots.d;positivity
  obtain ⟨hp,_,hl,_⟩ := Axis.Certificate.bracket hs.1 ht ht₀.le hy hn
  obtain ⟨hk,ha⟩ := root_formula hs ht he
  have h₁ : K*Roots.d n t (lowQ.atX y t) ≤ Roots.b n t (lowQ.atX y t) := by
    unfold Roots.b Roots.d at hk ⊢
    linarith only [hk,mul_nonneg (sub_pos.mpr hs.2.1).le
      (mul_nonneg hr.le (sub_nonneg.mpr hl))]
  have h₂ : Roots.a n t (lowP.atX y t) ≤ Roots.a n t (logRate n (n-1) t) := by
    unfold Roots.a
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hp hr.le)
  have hβ : 0 ≤ (β s:ℝ)/1000 := by cases s <;> norm_num [β]
  apply le_of_mul_le_mul_right _ hn'
  rw [ha]
  refine le_trans ?_ h₂
  apply le_of_mul_le_mul_right _ hd
  refine le_trans ?_ (corner hs ht he hy hn)
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hβ) hn'.le]

private lemma tangent {A B ρ : ℝ} (hA : 0 ≤ A) (hρ : 0 < ρ) (r : ℝ) :
    (2*A/ρ+(B-A/ρ^2)*r)*r ≤ A+B*r^2 := by
  field_simp
  linarith only [mul_nonneg hA (sq_nonneg (r-ρ))]

/-- The third support also holds with the slightly larger intercept .920. -/
theorem lower_strong (hs : s.Covers n K) (ht : t ∈ band n) (ht₀ : 0 < t)
    (he : SignedTangent.H n t = K * SignedTangent.L n t) :
    (if s = .third then 0.920 else a s) + b s*C16.xCoord s (√K) ≤ tangentRoot n K t := by
  have hk := zero_lt_one.trans hs.2.1
  have hr := sqrt_pos.mpr hk
  have h := radial hs ht ht₀ he
  have hw := C16.covers_rectangle hs
  cases s with
  | first =>
    have hp : 0 < (n:ℝ) := by linarith [hs.1]
    have hm : 2 < (n:ℝ)-1 := by linarith [hs.1]
    have hq := q_pos hp hm ht
    have hz := q_pos hp hm (show (0:ℝ) ∈ band n from
      ⟨neg_lt_zero.mpr (sqrt_pos.mpr hp),sqrt_pos.mpr hp⟩)
    let c := q n (n-1) t/(2*q n (n-1) 0)
    have hc : 0.995 ≤ tangentValue n c t := by
      rw [tangentValue,show c* (2*q n (n-1) 0) = q n (n-1) t from
        div_mul_cancel₀ _ (by positivity),div_self hq.ne']
      norm_num
    have hl := (((Roots.result hs ht ht₀ he).signs c hc).bounds hs ht ht₀ he).1
    simpa [a,b,Strip.b] using hl
  | second =>
    have hl := tangent (B := 0.302) (by norm_num : (0:ℝ) ≤ 0.615)
      (by norm_num : (0:ℝ) < 1.85) (√K)
    rw [sq_sqrt hk.le] at hl
    norm_num [α,β,a,b,C16.rectangle,C16.xCoord] at h hw ⊢
    apply le_of_mul_le_mul_right _ hr
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith only [hw.1,hw.2.1]) hr.le)
      (hl.trans (by linarith only [h]))
  | third =>
    have hl := tangent (B := 0.230) (by norm_num : (0:ℝ) ≤ 0.912)
      (by norm_num : (0:ℝ) < 2.33) (√K)
    rw [sq_sqrt hk.le] at hl
    norm_num [α,β,a,b,C16.rectangle,C16.xCoord] at h hw ⊢
    apply le_of_mul_le_mul_right _ hr
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith only [hw.1,hw.2.1]) hr.le)
      (hl.trans (by linarith only [h]))

theorem lower (hs : s.Covers n K) (ht : t ∈ band n) (ht₀ : 0 < t)
    (he : SignedTangent.H n t = K * SignedTangent.L n t) :
    a s + b s * C16.xCoord s (√K) ≤ tangentRoot n K t := by
  refine le_trans (add_le_add_left ?_ _) (lower_strong hs ht ht₀ he)
  cases s <;> norm_num [a]

end
end SphericalCovering.AngularLoss.Exterior.SupportCenter
