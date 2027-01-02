module

public import ExteriorIBP
public import ExteriorC16Guide

@[expose] public section

/-! Two-state integration by parts for (C16). The abscissa is independent
of `T` throughout the recurrence, including at the two ends of the ray. -/
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16
open Diagonal Real SignedTangent ConeTransfer MeasureTheory Set Filter Topology Finset

variable {n k : ℕ} {x K T : ℝ}

def P (n : ℕ) (K T x : ℝ) (m : ℕ) := mixed n K T x m 0 0

def Q (n : ℕ) (K T x : ℝ) (m : ℕ) := mixed n K T x (m-1) 1 0

def Y (n : ℕ) (K T x : ℝ) (m : ℕ) := mixed n K T x (m-1) 0 1

def W (n : ℕ) (K T x : ℝ) (m : ℕ) :=
  T*Q n K T x m - (1-1/(n:ℝ))*√K*Y n K T x m

lemma P_zero (n : ℕ) (K T x : ℝ) : P n K T x 0 = angularM n x := by
  simp [P,mixed,base]

lemma Q_one (n : ℕ) (K T x : ℝ) : Q n K T x 1 = angularN n x := by
  simp [Q,mixed,retained]

private def D (n : ℕ) (x y : ℝ) := 1+(2*x*y+y^2)/(n:ℝ)
private def w (n : ℕ) (x r y : ℝ) := D n x y ^ (-r/2)
private def L (n : ℕ) (K T y : ℝ) := T+√K/n*y
private def p (n : ℕ) (K T x : ℝ) (m : ℕ) (y : ℝ) :=
  L n K T y^m * w n x (n+m:ℝ) y
private def q (n : ℕ) (K T x : ℝ) (m : ℕ) (y : ℝ) :=
  L n K T y^m * w n x ((n:ℝ)+m+1) y

private lemma pos (hn : 0 < (n:ℝ)) (hx : x ∈ band n) (y : ℝ) : 0 < D n x y := by
  have h := rad_pos hn hx
  unfold rad at h
  unfold D
  field_simp
  linarith only [h,sq_nonneg (x+y)]

private lemma w_eq (hn : 0 < (n:ℝ)) (hx : x ∈ band n) (m : ℕ) (y : ℝ) :
    w n x (n+m:ℝ) y = angularZ n x y^m * angularKernel n x y := by
  have hv := pos hn hx y
  unfold D at hv
  unfold w D angularZ angularKernel
  rw [Real.sqrt_eq_rpow,← Real.rpow_neg hv.le,← Real.rpow_mul_natCast hv.le,
    ← Real.rpow_add hv]
  congr 1
  ring

private lemma moments (hn : 3 < (n:ℝ)) (hx : x ∈ band n) (m : ℕ) :
    IntegrableOn (p n K T x m) (Ioi 0) ∧ IntegrableOn (q n K T x m) (Ioi 0) ∧
    IntegrableOn (fun y => y*q n K T x m y) (Ioi 0) ∧
    (∫ y in Ioi 0, p n K T x m y) = P n K T x m ∧
    (∫ y in Ioi 0, q n K T x m y) = Q n K T x (m+1) ∧
    (∫ y in Ioi 0, y*q n K T x m y) = Y n K T x (m+1) := by
  have hp : 0 < (n:ℝ) := by linarith
  have hs (y : ℝ) : S n K T (angularZ n x y,y*angularZ n x y) = L n K T y * angularZ n x y := by
    unfold S L
    ring
  have hi (a b : ℕ) := Diagonal.integrable hn hx
    (f := fun z => z.1^a*z.2^b*S n K T z^m) (by unfold S; fun_prop)
  unfold P Q Y
  simp only [Nat.add_sub_cancel,← mixed_exact hn hx,bracket,hs,pow_one,pow_zero,one_mul,mul_one,
    mul_pow,mul_assoc] at hi ⊢
  have hq (y : ℝ) : q n K T x m y = angularZ n x y *
      (L n K T y^m * (angularZ n x y^m * angularKernel n x y)) := by
    rw [q,show (n:ℝ)+m+1 = n+↑(m+1:ℕ) by push_cast;ring,w_eq hp hx,pow_succ]
    ring
  have h₀ := hi 0 0
  have h₁ := hi 1 0
  have h₂ := hi 0 1
  change IntegrableOn (fun y => p n K T x m y) _ ∧ IntegrableOn (fun y => q n K T x m y) _ ∧ _
  simp only [p,w_eq hp hx,hq,pow_zero,pow_one,one_mul,and_true] at h₀ h₁ h₂ ⊢
  exact ⟨h₀,h₁,h₂⟩

lemma P_succ (hn : 3 < (n:ℝ)) (hx : x ∈ band n) (m : ℕ) :
    P n K T x (m+1) = T*Q n K T x (m+1) + √K/n*Y n K T x (m+1) := by
  obtain ⟨_,hq,hy,_,hQ,hY⟩ := moments (K := K) (T := T) hn hx m
  rw [← (moments hn hx (m+1)).2.2.2.1,← hQ,← hY,← integral_const_mul,← integral_const_mul,
    ← integral_add (hq.const_mul _) (hy.const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [p,q,Nat.cast_add,Nat.cast_one,← add_assoc (n:ℝ),pow_succ,L]
  ring

private lemma w_deriv (hn : 0 < (n:ℝ)) (hx : x ∈ band n) (r y : ℝ) :
    HasDerivAt (w n x r) (-(r/n)*(x+y)*w n x (r+2) y) y := by
  have hd : HasDerivAt (D n x) (2*(x+y)/n) y := by
    refine (((((hasDerivAt_id' y).const_mul (2*x)).add ((hasDerivAt_id' y).pow 2)).div_const
      (n:ℝ)).const_add 1).congr_deriv ?_
    norm_num
    ring
  refine (hd.rpow_const (p := -r/2) (.inl (pos hn hx y).ne')).congr_deriv ?_
  rw [w,show -r/2-1 = -(r+2)/2 by ring]
  ring

private lemma w_zero (n : ℕ) (x r : ℝ) : w n x r 0 = 1 := by simp [w,D]

/-- Each affine factor costs at most a single power of the square root of D. -/
private lemma decay (hn : 0 < (n:ℝ)) (hx : x ∈ band n) (a b c d : ℝ) (m : ℕ)
    {r : ℝ} (hr : (m:ℝ)+1 < r) :
    Tendsto (fun y => (a+b*y)*(c+d*y)^m*w n x r y) atTop (𝓝 0) := by
  have ht : Tendsto (D n x) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ tendsto_id
    filter_upwards [eventually_ge_atTop ((n:ℝ)-2*x),eventually_ge_atTop (0:ℝ)] with y hy hy'
    change y ≤ 1+(2*x*y+y^2)/(n:ℝ)
    field_simp
    nlinarith only [hn,mul_le_mul_of_nonneg_right hy hy']
  let B (a b : ℝ) := |a-b*x|+|b| * √n
  have hl := ((tendsto_rpow_atTop (show 0 < (r-(m+1:ℝ))/2 by linarith)).comp ht).inv_tendsto_atTop
  have hb := hl.const_mul (B a b * B c d ^ m)
  rw [mul_zero] at hb
  apply squeeze_zero_norm' _ hb
  filter_upwards [ht.eventually (eventually_ge_atTop 1)] with y hy
  have hv := pos hn hx y
  have hz : |x+y| ≤ √n * √(D n x y) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,sq_sqrt hn.le,sq_sqrt hv.le,D,mul_add,mul_div_cancel₀ _ hn.ne']
    have h := rad_pos hn hx
    unfold rad at h
    linarith
  have he (a b : ℝ) : |a+b*y| ≤ B a b * √(D n x y) := by
    unfold B
    rw [show a+b*y = a-b*x+b*(x+y) by ring,add_mul,mul_assoc]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · exact le_mul_of_one_le_right (abs_nonneg _) (by simpa using sqrt_le_sqrt hy)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)
  simp only [w,Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos (Real.rpow_pos_of_pos hv _),
    Pi.inv_apply,Function.comp_apply]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (he a b)
    (pow_le_pow_left₀ (abs_nonneg _) (he c d) m) (by positivity) ((abs_nonneg _).trans (he a b)))
    (Real.rpow_pos_of_pos hv _).le).trans_eq ?_
  rw [mul_pow,mul_mul_mul_comm,← pow_succ',mul_assoc,Real.sqrt_eq_rpow (D n x y),
    ← Real.rpow_mul_natCast hv.le,← Real.rpow_add hv,← Real.rpow_neg hv.le]
  push_cast
  rw [show 1/2*((m:ℝ)+1)+ -r/2 = -((r-(m+1:ℝ))/2) by ring]

private lemma L_deriv (n : ℕ) (K T y : ℝ) : HasDerivAt (L n K T) (√K/n) y := by
  unfold L
  simpa only [mul_one] using ((hasDerivAt_id' y).const_mul (√K/n)).const_add T

private lemma Y_ibp (hn : 3 < (n:ℝ)) (hx : x ∈ band n) (m : ℕ) :
    (1+((m:ℝ)-1)*(1/n))*(Y n K T x (m+1)+x*Q n K T x (m+1)) =
      T^m + (m:ℝ)*(√K/n)*P n K T x (m-1) := by
  have hp : 0 < (n:ℝ) := by linarith
  let f := 1+((m:ℝ)-1)*(1/n)
  let r := (n:ℝ)+m-1
  have hd (y : ℝ) : HasDerivAt (fun z => L n K T z^m*w n x r z)
      ((m:ℝ)*(√K/n)*p n K T x (m-1) y -
        f*(y*q n K T x m y + x*q n K T x m y)) y := by
    refine (((L_deriv n K T y).pow m).fun_mul (w_deriv hp hx r y)).congr_deriv ?_
    rw [show r+2 = (n:ℝ)+m+1 by unfold r;ring,show r/(n:ℝ) = f by unfold r f;field_simp;ring]
    simp only [Pi.pow_apply]
    cases m with
    | zero => simp only [q,Nat.cast_zero,zero_mul];ring
    | succ m =>
      have he : r = (n:ℝ)+m := by unfold r;push_cast;ring
      rw [he]
      simp only [p,q,Nat.succ_sub_one]
      ring
  obtain ⟨_,hq,hy,_,hQ,hY⟩ := moments (K := K) (T := T) hn hx m
  obtain ⟨hi,_,_,hP,_⟩ := moments (K := K) (T := T) hn hx (m-1)
  have ha := hi.const_mul ((m:ℝ)*(√K/n))
  have hb : IntegrableOn (fun y => y*q n K T x m y + x*q n K T x m y) (Ioi 0) :=
    hy.add (hq.const_mul x)
  have ht := decay hp hx 1 0 T (√K/n) m (r := r) (by unfold r; linarith)
  simp only [zero_mul,add_zero,one_mul] at ht
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0:ℝ)) (fun y _ => hd y)
    (ha.sub (hb.const_mul f)) ht
  rw [integral_sub ha (hb.const_mul f),integral_const_mul,integral_const_mul,
    integral_add hy (hq.const_mul x),integral_const_mul,hP,hQ,hY,w_zero,
    show L n K T 0 = T by simp [L],mul_one] at h
  change f*_ = _
  linarith only [h]

lemma Y_one (hn : 3 < (n:ℝ)) (hx : x ∈ band n) :
    (1-1/(n:ℝ))*(Y n K T x 1+x*Q n K T x 1) = 1 := by
  simpa [sub_eq_add_neg] using Y_ibp (K := K) (T := T) hn hx 0

lemma Y_step (hn : 3 < (n:ℝ)) (hx : x ∈ band n) (m : ℕ) :
    (1+(m:ℝ)*(1/n))*(Y n K T x (m+2)+x*Q n K T x (m+2)) =
      T^(m+1) + ((m:ℝ)+1)*(√K/n)*P n K T x m := by
  simpa only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,add_sub_cancel_right] using
    Y_ibp (K := K) (T := T) hn hx (m+1)

private lemma primitive_algebra (m : ℕ) (a t s u z l h d v : ℝ)
    (h₁ : u*h = t*a*l - (t*a^2+s*u^2)) (h₂ : a*d-z*h = s*l) :
    (t*a*l^m+h*(↑m*l^(m-1)*u))*(d*v) + h*l^m*(-(1+↑m*t)*z*v) =
      s*(1+↑m*t)*(l^(m+1)*v) - a*(1-t)*(l^m*(d*v)) -
        ↑m*(t*a^2+s*u^2)*(l^(m-1)*(d*v)) := by
  have he : (m:ℝ)*l^(m-1)*l = (m:ℝ)*l^m := by
    cases m with
    | zero => simp
    | succ m => rw [Nat.succ_sub_one,pow_succ,mul_assoc]
  rw [pow_succ]
  linear_combination (m:ℝ)*l^(m-1)*d*v*h₁ + (1+↑m*t)*l^m*v*h₂ + t*a*d*v*he

/-- Use a single primitive with affine factor `t*a*(x+y)-s*u`. This
combines the two integrations by parts without dividing by either slope. -/
lemma Q_step (hn : 3 < (n:ℝ)) (hx : x ∈ band n) (m : ℕ) :
    (1-1/(n:ℝ)*x^2)*(1+(m:ℝ)*(1/n))*Q n K T x (m+2) =
      (T-√K/n*x)*(1-1/(n:ℝ))*P n K T x m +
      (m:ℝ)*(1/(n:ℝ)*(T-√K/n*x)^2+(1-1/(n:ℝ)*x^2)*(√K/n)^2)*Q n K T x m +
      (√K/n-1/(n:ℝ)*x*T)*T^m := by
  have hp : 0 < (n:ℝ) := by linarith
  let t := 1/(n:ℝ)
  let u := √K/n
  let s := 1-t*x^2
  let a := T-u*x
  let b := t*x*T-u
  let f := 1+(m:ℝ)*t
  let g := (m:ℝ)*(t*a^2+s*u^2)
  let r := (n:ℝ)+m
  have hd (y : ℝ) : HasDerivAt (fun z => (b+t*a*z)*L n K T z^m*w n x r z)
      (s*f*q n K T x (m+1) y - a*(1-t)*p n K T x m y - g*q n K T x (m-1) y) y := by
    have ha : HasDerivAt (fun z => b+t*a*z) (t*a) y := by
      simpa only [mul_one] using ((hasDerivAt_id' y).const_mul (t*a)).const_add b
    have hw : w n x r y = D n x y*w n x (r+2) y := by
      unfold w
      rw [show -r/2 = 1+ -(r+2)/2 by ring,Real.rpow_add (pos hp hx y),Real.rpow_one]
    have he : g*q n K T x (m-1) y = g*(L n K T y^(m-1)*w n x r y) := by
      cases m with
      | zero => simp [g]
      | succ m =>
        rw [q,Nat.succ_sub_one,show r = (n:ℝ)+m+1 by unfold r;push_cast;ring]
    refine ((ha.fun_mul ((L_deriv n K T y).pow m)).fun_mul (w_deriv hp hx r y)).congr_deriv ?_
    rw [he,show q n K T x (m+1) y = L n K T y^(m+1)*w n x (r+2) y by
          rw [q,show (n:ℝ)+↑(m+1:ℕ)+1 = r+2 by unfold r;push_cast;ring],
        show p n K T x m y = L n K T y^m*w n x r y from rfl,hw,
        show r/(n:ℝ) = f by unfold r f t;field_simp]
    simp only [Pi.pow_apply]
    apply primitive_algebra m a t s u (x+y) (L n K T y) (b+t*a*y) (D n x y) (w n x (r+2) y)
    · unfold b a s u L
      ring
    · unfold b a s u t L D
      ring
  obtain ⟨hi,_,_,hP,_⟩ := moments (K := K) (T := T) hn hx m
  obtain ⟨_,hj,_,_,hQ,_⟩ := moments (K := K) (T := T) hn hx (m+1)
  obtain ⟨_,hl,_,_,hR,_⟩ := moments (K := K) (T := T) hn hx (m-1)
  have ha := hj.const_mul (s*f)
  have hb := hi.const_mul (a*(1-t))
  have hc := hl.const_mul g
  have hab : IntegrableOn (fun y => s*f*q n K T x (m+1) y - a*(1-t)*p n K T x m y) (Ioi 0) :=
    ha.sub hb
  have ht := decay hp hx b (t*a) T u m (r := r) (by unfold r; linarith)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0:ℝ)) (fun y _ => hd y)
    (hab.sub hc) ht
  have he : g*Q n K T x (m-1+1) = g*Q n K T x m := by
    cases m with
    | zero => simp [g]
    | succ m => rfl
  rw [integral_sub hab hc,integral_sub ha hb,integral_const_mul,integral_const_mul,
    integral_const_mul,hP,hQ,hR,he,w_zero,mul_zero,add_zero,show L n K T 0 = T by simp [L],mul_one] at h
  change s*f*Q n K T x (m+1+1) = a*(1-t)*P n K T x m + g*Q n K T x m + (u-t*x*T)*T^m
  unfold b at h
  linarith only [h]

lemma Q_two (hn : 3 < (n:ℝ)) (hx : x ∈ band n) :
    (1-1/(n:ℝ)*x^2)*Q n K T x 2 =
      (T-√K/n*x)*(1-1/(n:ℝ))*angularM n x + (√K/n-1/(n:ℝ)*x*T) := by
  simpa [P_zero] using Q_step (K := K) (T := T) hn hx 0

lemma mixed_deriv (hn : 3 < (n:ℝ)) (hx : x ∈ band n) (i a b : ℕ) :
    HasDerivAt (fun z => mixed n K T z i a b) (mixedX n K T x i a b) x := by
  unfold mixed mixedX
  apply HasDerivAt.fun_sum
  intro j hj
  exact (moment_deriv hn hx (by have := mem_range.mp hj;omega : j+b ≤ i+a+b)).const_mul _

lemma W_deriv (hn : 3 < (n:ℝ)) (hx : x ∈ band n) (i : ℕ) :
    HasDerivAt (fun z => W n K T z (i+1))
      (T*mixedX n K T x i 1 0 - (1-1/(n:ℝ))*√K*mixedX n K T x i 0 1) x :=
  ((mixed_deriv (K := K) (T := T) hn hx i 1 0).const_mul T).sub
    ((mixed_deriv hn hx i 0 1).const_mul ((1-1/(n:ℝ))*√K))

lemma expansion_P (n : ℕ) (K T x : ℝ) (k : ℕ) (B : ℕ → ℝ) :
    expansion n K T x k B 0 0 = ∑ i ∈ range (k+1), B i*P n K T x i := rfl

lemma expansion_Q (n : ℕ) (K T x : ℝ) (k : ℕ) (C : ℕ → ℝ) :
    expansion n K T x k C 1 0 = ∑ i ∈ range (k+1), C i*Q n K T x (i+1) := rfl

lemma expansion_Y (n : ℕ) (K T x : ℝ) (k : ℕ) (C : ℕ → ℝ) :
    expansion n K T x k C 0 1 = ∑ i ∈ range (k+1), C i*Y n K T x (i+1) := rfl

lemma correction_W (n : ℕ) (K T x : ℝ) (k : ℕ) (H : ℕ → ℝ) :
    correction n K T x k H = ∑ i ∈ range (k+1), H i*W n K T x (i+1) := by
  rw [correction, expansion_Q, expansion_Y, Finset.mul_sum, Finset.mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by unfold W;ring

open Slope
variable {s : Strip} {c γ : ℝ} {H C B : ℕ → ℝ}

lemma first_eq (hk : 0 < K) :
    Diagonal.first s n K c γ k H C T =
      c*(2*angularM n 0)*angularG₀ n (axis n K T) -
      (∑ i ∈ range (k+1), H i*W n K T (axis n K T) (i+1)) -
      angularM n (axis n K T)*guide s γ T := by
  have h : √K*axis n K T = n*regularA n K*T := by
    unfold axis
    rw [← mul_assoc,mul_div_cancel₀ _ (sqrt_pos.mpr hk).ne']
  rw [Diagonal.first,numerator,h,sub_self,zero_mul,sub_zero,correction_W]

lemma secondAt_eq (hn : 3 < (n:ℝ)) (hx : axis n K T ∈ band n) :
    secondAt s n K c γ k H C T =
      c*(2*angularM n 0)*deriv (angularG₀ n) (axis n K T) -
      (∑ i ∈ range (k+1), H i*deriv (fun z => W n K T z (i+1)) (axis n K T)) -
      √K*(∑ i ∈ range (k+1), C i*Q n K T (axis n K T) (i+1)) -
      deriv (angularM n) (axis n K T)*guide s γ T := by
  have hp : 0 < (n:ℝ) := by linarith
  have hv := sub_pos.mpr ((div_lt_one hp).mpr (sub_pos.mp (rad_pos hp hx)))
  have he : T*expansionX n K T (axis n K T) k H 1 0 -
      (1-1/(n:ℝ))*√K*expansionX n K T (axis n K T) k H 0 1 =
      ∑ i ∈ range (k+1), H i*deriv (fun z => W n K T z (i+1)) (axis n K T) := by
    rw [expansionX,expansionX,Finset.mul_sum,Finset.mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [(W_deriv hn hx i).deriv]
    ring
  unfold secondAt second
  dsimp only
  rw [(G_deriv hv).deriv,(M_deriv hn hx).deriv,he,expansion_Q,neg_mul,sub_neg_eq_add]

lemma thirdAt_eq :
    thirdAt n K k C B T =
      √K*(∑ i ∈ range (k+1), C i*Y n K T (axis n K T) (i+1)) -
      ∑ i ∈ range (k+1), B i*P n K T (axis n K T) i := rfl

end SphericalCovering.AngularLoss.Exterior.C16
