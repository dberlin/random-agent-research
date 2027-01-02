module

public import ChartExitTail
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

/-! # Finite affine reference series

The degree-21 binomial truncation solves the real-power differential equation
up to one residual monomial. Two polynomial barriers control that residual
under the same ratio test as in the shared charts, without taking an infinite
sum. The signed primitive error is a constant-coefficient error before
integration, including when the affine displacement is negative. -/
noncomputable section
namespace SphericalCovering.ChartSeries
open Real Set Polynomial ChartConcentration ChartIdent

variable {n m : ℕ} {p x y u c v z : ℝ}

def bin (p : ℝ) : ℕ → ℝ
  | 0 => 1
  | i+1 => bin p i*(p-i)/(i+1:ℝ)

def trunc (p : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | i+1 => trunc p i + C (bin p (i+1))*X^(i+1)

lemma trunc_zero (p : ℝ) (m : ℕ) : (trunc p m).eval 0 = 1 := by
  induction m with
  | zero => simp [trunc]
  | succ i ih => simp [trunc,ih]

lemma residual (p x : ℝ) (m : ℕ) :
    (1+x)*(trunc p m).derivative.eval x - p*(trunc p m).eval x =
      (m-p)*bin p m*x^m := by
  induction m with
  | zero => simp [trunc,bin]
  | succ i ih =>
    have hb : bin p (i+1)*(i+1:ℝ) = bin p i*(p-i) := div_mul_cancel₀ _ (by positivity)
    rw [trunc,derivative_add,derivative_C_mul,derivative_X_pow]
    simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    rw [pow_succ]
    linarith only [ih,congrArg (· * x^i) hb]

def radius (p u : ℝ) := 2*|bin p 21| * u^21

private def barrier (p a : ℝ) : ℝ[X] := C a*trunc p 21 + C (2*|bin p 21|)*X^21

private lemma barrier_deriv (hp : 0 ≤ p) (hu : u*(1+p/22) < 45/100) (hx : |x| ≤ u)
    {a : ℝ} (ha : |a| ≤ 1) :
    p*(barrier p a).eval x ≤ (1+x)*(barrier p a).derivative.eval x := by
  have hr : |(21-p)*x| ≤ 10 := by
    rw [abs_mul]
    have ht : |21-p| ≤ 22+p := abs_le.mpr ⟨by linarith,by linarith⟩
    exact (mul_le_mul ht hx (abs_nonneg _) (by positivity)).trans (by linarith only [hu])
  have hs : |a*bin p 21*((21-p)*x)| ≤ |bin p 21| * 10 := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) ha) hr (abs_nonneg _) (abs_nonneg _)
  have hpos : 0 ≤ a*bin p 21*((21-p)*x) + 2*|bin p 21| * (21+(21-p)*x) := by
    linarith only [(abs_le.mp hs).1,mul_le_mul_of_nonneg_left (abs_le.mp hr).1
      (abs_nonneg (bin p 21)),abs_nonneg (bin p 21)]
  have he := residual p x 21
  norm_num only [Nat.cast_ofNat] at he
  rw [barrier,derivative_add,derivative_C_mul,derivative_C_mul,derivative_X_pow]
  norm_num only [eval_add,eval_mul,eval_C,eval_pow,eval_X,Nat.cast_ofNat,Nat.reduceSub]
  linarith only [congrArg (a*·) he,mul_nonneg hpos (by positivity : 0 ≤ x^20)]

private lemma compare (hp : 0 ≤ p) (hu : u*(1+p/22) < 45/100)
    (hx : |x| ≤ u) (hy : |y| ≤ u) (hxy : x ≤ y) {a : ℝ} (ha : |a| ≤ 1) :
    (barrier p a).eval x/(1+x)^p ≤ (barrier p a).eval y/(1+y)^p := by
  let g := fun z => (barrier p a).eval z/(1+z)^p
  have hu' : u < 1 := by linarith only [hu,mul_nonneg ((abs_nonneg x).trans hx) hp]
  have hd (z : ℝ) (hz : z ∈ Icc x y) : ∃ d, HasDerivAt g d z ∧ 0 ≤ d := by
    have hz' : |z| ≤ u := abs_le.mpr ⟨(abs_le.mp hx).1.trans hz.1,hz.2.trans (abs_le.mp hy).2⟩
    have h₁ : 0 < 1+z := by linarith [(abs_le.mp hz').1]
    have h₂ := rpow_pos_of_pos h₁ p
    refine ⟨_,((barrier p a).hasDerivAt z).fun_div
      (((hasDerivAt_id' z).const_add 1).rpow_const (p := p) (Or.inl h₁.ne')) h₂.ne',
      div_nonneg ?_ (sq_nonneg _)⟩
    rw [rpow_sub_one h₁.ne']
    field_simp
    linarith only [mul_le_mul_of_nonneg_left (barrier_deriv hp hu hz' ha) h₂.le]
  have hc : ContinuousOn g (Icc x y) := fun z hz => (hd z hz).choose_spec.1.continuousAt.continuousWithinAt
  apply monotoneOn_of_deriv_nonneg (convex_Icc x y) hc _ _ (left_mem_Icc.mpr hxy)
    (right_mem_Icc.mpr hxy) hxy
  · intro z hz
    exact (hd z (interior_subset hz)).choose_spec.1.differentiableAt.differentiableWithinAt
  · intro z hz
    obtain ⟨_,hd',hle⟩ := hd z (interior_subset hz)
    rwa [hd'.deriv]

/-- Degree 21, including half-integral exponents, tested by a single ratio. -/
theorem binomial (hp : 0 ≤ p) (hu : u*(1+p/22) < 45/100) (hx : |x| ≤ u) :
    |(1+x)^p-(trunc p 21).eval x| ≤ radius p u := by
  have hu₀ := (abs_nonneg x).trans hx
  have hu' : u < 1 := by linarith only [hu,mul_nonneg hu₀ hp]
  have hpos := rpow_pos_of_pos (by linarith [(abs_le.mp hx).1] : 0 < 1+x) p
  have hz : |(0:ℝ)| ≤ u := by simpa using hu₀
  have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx 21)
    (by positivity : 0 ≤ 2*|bin p 21|)
  unfold radius
  rcases le_total 0 x with h|h
  · have ha := compare hp hu hz hx h (a := 1) (by norm_num)
    have hb := compare hp hu hz hx h (a := -1) (by norm_num)
    simp only [barrier,eval_add,eval_mul,eval_C,eval_pow,eval_X,trunc_zero,one_mul,mul_one,
      zero_pow (by decide : 21 ≠ 0),mul_zero,add_zero,one_rpow,div_one,le_div_iff₀ hpos] at ha hb
    rw [abs_of_nonneg h] at he
    exact abs_le.mpr ⟨by linarith only [ha,hb,he],by linarith only [ha,hb,he]⟩
  · have ha := compare hp hu hx hz h (a := 1) (by norm_num)
    have hb := compare hp hu hx hz h (a := -1) (by norm_num)
    simp only [barrier,eval_add,eval_mul,eval_C,eval_pow,eval_X,trunc_zero,one_mul,mul_one,
      zero_pow (by decide : 21 ≠ 0),mul_zero,add_zero,one_rpow,div_one,div_le_iff₀ hpos] at ha hb
    rw [abs_of_nonpos h] at he
    exact abs_le.mpr ⟨by linarith only [ha,hb,he],by linarith only [ha,hb,he]⟩

def primitive (P : ℝ[X]) : ℝ[X] :=
  ∑ i ∈ P.support, C (P.coeff i/(i+1:ℝ))*X^(i+1)

lemma primitive_zero (P : ℝ[X]) : (primitive P).eval 0 = 0 := by
  simp [primitive,eval_finsetSum]

lemma primitive_deriv (P : ℝ[X]) : (primitive P).derivative = P := by
  rw [primitive,derivative_sum]
  apply Eq.trans _ P.as_sum_support_C_mul_X_pow.symm
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [derivative_C_mul,derivative_X_pow,Nat.add_sub_cancel,← mul_assoc,← C_mul,
    Nat.cast_add,Nat.cast_one,div_mul_cancel₀ _ (by positivity)]

/-! ## The affine reference -/

/-- The quadratic has no constant term. -/
def U (c v : ℝ) : ℝ[X] := C (-2*c*v/(1-c^2))*X + C (-v^2/(1-c^2))*X^2

def u₁ (c v : ℝ) := |-2*c*v/(1-c^2)| + |-v^2/(1-c^2)|

def series (p c v : ℝ) := (trunc p 21).comp (U c v)

/-- The largest exponent's ratio test implies all four ratio tests. -/
structure Test (n : ℕ) (c v : ℝ) : Prop where
  dim : 3 < n
  left : 0 < c-|v|
  right : c+|v| < 3/4
  ratio : u₁ c v*(1+((n:ℝ)/2)/22) < 45/100

lemma U_bound (c v : ℝ) (hz : |z| ≤ 1) : |(U c v).eval z| ≤ u₁ c v := by
  simp only [U,u₁,eval_add,eval_mul,eval_C,eval_pow,eval_X]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hz
  · rw [abs_mul,abs_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hz)

variable (h : Test n c v)
include h

lemma Test.mem (hz : |z| ≤ 1) : c+v*z ∈ Ioo (0:ℝ) (3/4) := by
  have he : |v*z| ≤ |v| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hz
  exact ⟨by linarith only [h.left,(abs_le.mp he).1],by linarith only [h.right,(abs_le.mp he).2]⟩

lemma Test.inner (hz : |z| ≤ 1) : c+v*z ∈ Ico (0:ℝ) 1 :=
  ⟨(h.mem hz).1.le,(h.mem hz).2.trans (by norm_num)⟩

lemma Test.center : c ∈ Ico (0:ℝ) 1 := by simpa using h.inner (z := 0) (by norm_num)

omit h in
private lemma gap (hc : x ∈ Ico (0:ℝ) 1) : 0 < 1-x^2 := by nlinarith [hc.1,hc.2]

lemma Test.U_eq (z : ℝ) : 1+(U c v).eval z = (1-(c+v*z)^2)/(1-c^2) := by
  have hd := gap h.center
  simp only [U,eval_add,eval_mul,eval_C,eval_pow,eval_X]
  field_simp
  ring

lemma Test.bound (hz : |z| ≤ 1) (hp : 0 ≤ p) (hle : p ≤ (n:ℝ)/2) :
    |((1-(c+v*z)^2)/(1-c^2))^p-(series p c v).eval z| ≤ radius p (u₁ c v) := by
  have he := (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (div_le_div_of_nonneg_right hle (by norm_num : (0:ℝ) ≤ 22)))
    (by unfold u₁; positivity : 0 ≤ u₁ c v)).trans_lt h.ratio
  rw [series,eval_comp,← h.U_eq]
  exact binomial hp he (U_bound c v hz)

omit h in
lemma exitI_deriv (hm : 2 < m) (hx : x ∈ Ico (0:ℝ) 1) :
    HasDerivAt (exitI m) (-((1-x^2)^((m:ℝ)/2-1))) x := by
  have hd := SignedTangent.q_deriv 1 x (by exact_mod_cast hm : (2:ℝ) < m)
  rw [SignedTangent.f,SignedTangent.rad,show ((m:ℝ)-2)/2 = (m:ℝ)/2-1 by ring] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds (show x ∈ Ioo (-1:ℝ) 1 from
    ⟨by linarith [hx.1],hx.2⟩)] with y hy
  simpa using (q_exitI zero_lt_one hm (Ioo_subset_Icc_self hy)).symm

omit h in
lemma exitH_eq (m : ℕ) (hx : x ∈ Ico (0:ℝ) 1) :
    exitH m x = (1-x^2)^((m:ℝ)/2)/(m*exitI m x) := by
  rw [exitH,sin_arccos,sqrt_eq_rpow,← rpow_mul_natCast (gap hx).le,show 1/(2:ℝ)*m = (m:ℝ)/2 by ring]

def scale (m : ℕ) (c v : ℝ) := m*exitH m c*v/(1-c^2)

lemma Test.normalized_deriv (hm : 2 < m) (hz : |z| ≤ 1) :
    HasDerivAt (fun y => exitI m (c+v*y)/exitI m c)
      (-(scale m c v * ((1-(c+v*z)^2)/(1-c^2))^((m:ℝ)/2-1))) z := by
  have hd := gap h.center
  have hd' := gap (h.inner hz)
  have hi := exitI_pos m h.center.2
  have hm' : 0 < (m:ℝ) := by positivity
  have hr := rpow_pos_of_pos hd ((m:ℝ)/2)
  refine (((exitI_deriv hm (h.inner hz)).comp z
    (((hasDerivAt_id' z).const_mul v).const_add c)).div_const (exitI m c)).congr_deriv ?_
  rw [scale,exitH_eq m h.center,div_rpow hd'.le hd.le,rpow_sub_one hd.ne']
  field_simp

omit h in
private lemma mean_value {g d : ℝ → ℝ} (hz : |z| ≤ 1)
    (hd : ∀ y, |y| ≤ 1 → HasDerivAt g (d y) y) :
    ∃ y, |y| ≤ 1 ∧ g z-g 0 = z*d y := by
  have aux {a b : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1) (hab : a < b) :
      ∃ y, |y| ≤ 1 ∧ g b-g a = (b-a)*d y := by
    have hi (y : ℝ) (hy : y ∈ Icc a b) := abs_le.mpr ⟨ha.trans hy.1,hy.2.trans hb⟩
    obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope g d hab
      (fun y hy => (hd y (hi y hy)).continuousAt.continuousWithinAt)
      (fun y hy => hd y (hi y (Ioo_subset_Icc_self hy)))
    exact ⟨y,hi y (Ioo_subset_Icc_self hy),by rw [he,mul_div_cancel₀ _ (sub_pos.mpr hab).ne']⟩
  rcases lt_trichotomy 0 z with h|h|h
  · simpa using aux (by norm_num) (abs_le.mp hz).2 h
  · exact ⟨0,by norm_num,by simp [← h]⟩
  obtain ⟨y,hy,he⟩ := aux (abs_le.mp hz).1 (by norm_num) h
  exact ⟨y,hy,by linarith only [he]⟩

/-- `ε` is the constant added to the integrand, not to its primitive. -/
lemma Test.integrated (hm : 2 < m) (hmn : m ≤ n) (hz : |z| ≤ 1) :
    ∃ ε : ℝ, |ε| ≤ radius ((m:ℝ)/2-1) (u₁ c v) ∧
      exitI m (c+v*z)/exitI m c =
        1-scale m c v*((primitive (series ((m:ℝ)/2-1) c v)).eval z+z*ε) := by
  let p := (m:ℝ)/2-1
  let P := series p c v
  let g := fun y => exitI m (c+v*y)/exitI m c + scale m c v*(primitive P).eval y
  let err := fun y => ((1-(c+v*y)^2)/(1-c^2))^p-P.eval y
  have hd (y : ℝ) (hy : |y| ≤ 1) : HasDerivAt g (-(scale m c v*err y)) y := by
    have hP := (primitive P).hasDerivAt y
    rw [primitive_deriv] at hP
    refine ((h.normalized_deriv hm hy).add (hP.const_mul _)).congr_deriv ?_
    unfold err p; ring
  obtain ⟨y,hy,he⟩ := mean_value hz hd
  have hm' : (2:ℝ) < m := by exact_mod_cast hm
  have hmn' : (m:ℝ) ≤ n := by exact_mod_cast hmn
  refine ⟨err y,h.bound hy (by unfold p; linarith : 0 ≤ p) (by unfold p; linarith),?_⟩
  have hg : g 0 = 1 := by simp [g,primitive_zero,(exitI_pos m h.center.2).ne']
  rw [hg] at he
  change exitI m (c+v*z)/exitI m c = 1-scale m c v*((primitive P).eval z+z*err y)
  unfold g at he
  linarith only [he]

/-! ## Coupled normalization of the four polynomials -/

def numerator (m : ℕ) (c v ε : ℝ) : ℝ[X] :=
  C (exitH m c)*(series ((m:ℝ)/2) c v+C ε)

def denominator (m : ℕ) (c v ε : ℝ) : ℝ[X] :=
  1-C (scale m c v)*(primitive (series ((m:ℝ)/2-1) c v)+X*C ε)

omit h in
theorem denominator_zero (m : ℕ) (c v ε : ℝ) : (denominator m c v ε).eval 0 = 1 := by
  simp [denominator,primitive_zero]

omit h in
theorem numerator_eval (m : ℕ) (c v ε z : ℝ) :
    (numerator m c v ε).eval z = exitH m c*((series ((m:ℝ)/2) c v).eval z+ε) := by
  simp [numerator]

omit h in
theorem denominator_eval (m : ℕ) (c v ε z : ℝ) :
    (denominator m c v ε).eval z =
      1-scale m c v*((primitive (series ((m:ℝ)/2-1) c v)).eval z+z*ε) := by
  simp [denominator,mul_comm ε z]

structure Pair (m : ℕ) (c x A B : ℝ) : Prop where
  Apos : 0 < A
  Bpos : 0 < B
  ratio : B = exitI m x/exitI m c
  mean : exitH m x = A/B

lemma Test.pair (hm : 2 < m) (hmn : m ≤ n) (hz : |z| ≤ 1) :
    ∃ ε δ : ℝ, |ε| ≤ radius ((m:ℝ)/2) (u₁ c v) ∧
      |δ| ≤ radius ((m:ℝ)/2-1) (u₁ c v) ∧
      Pair m c (c+v*z) ((numerator m c v ε).eval z) ((denominator m c v δ).eval z) := by
  let p := (m:ℝ)/2
  let ε := ((1-(c+v*z)^2)/(1-c^2))^p-(series p c v).eval z
  have hmn' : (m:ℝ) ≤ n := by exact_mod_cast hmn
  obtain ⟨δ,hδ,hb⟩ := h.integrated hm hmn hz
  refine ⟨ε,δ,h.bound hz (by positivity) (by unfold p; linarith),hδ,?_⟩
  rw [numerator_eval,denominator_eval,← hb]
  have hi := exitI_pos m h.center.2
  have hj := exitI_pos m (h.inner hz).2
  have hd := gap h.center
  have he := gap (h.inner hz)
  have ha : (series p c v).eval z+ε = ((1-(c+v*z)^2)/(1-c^2))^p := by unfold ε; ring
  unfold p at ha
  rw [ha]
  have hf := h.center.1.trans_lt (exitH_bounds (by omega : 0 < m) h.center).1
  refine ⟨mul_pos hf (rpow_pos_of_pos (div_pos he hd) _),div_pos hj hi,rfl,?_⟩
  have hm' : 0 < (m:ℝ) := by positivity
  have hr := rpow_pos_of_pos hd ((m:ℝ)/2)
  rw [exitH_eq m (h.inner hz),exitH_eq m h.center,div_rpow he.le hd.le]
  field_simp

def E (n : ℕ) (x F G : ℝ) := F-((n-1:ℝ)/n)*x*G

def D (n : ℕ) (x F G : ℝ) := G/n-x*E n x F G

def T (n : ℕ) (c : ℝ) := exitI (n-1) c/exitI (n-1) (-1)

/-- All signs refer to the actual simultaneous choice of the four errors. -/
structure Values (n : ℕ) (c x a b F G : ℝ) : Prop where
  inner : x ∈ Ioo (0:ℝ) (3/4)
  lower : Pair (n-1) c x a b
  upper : Pair n c x F G
  Tpos : 0 < T n c
  Epos : 0 < E n x F G
  Dpos : 0 < D n x F G
  gap_pos : 0 < a-x*b
  gap_eq : exitH (n-1) x-x = (a-x*b)/b
  ell : exitEll n x = a/b*E n x F G/F
  line : exitL n x = F*(a-x*b)/(G*(1-x^2)*a)
  mult : multiplier n x = F/(a/b*D n x F G)
  price : exitPsi n x = 1/(T n c*b)

omit h in
private lemma values {a b F G : ℝ} (hn : 3 < n) (hc : c < 1) (hx : x ∈ Ioo (0:ℝ) (3/4))
    (hl : Pair (n-1) c x a b) (hu : Pair n c x F G) : Values n c x a b F G := by
  have hxi : x ∈ Ico (0:ℝ) 1 := ⟨hx.1.le,hx.2.trans (by norm_num)⟩
  have ha := hl.Apos
  have hb := hl.Bpos
  have hf := hu.Apos
  have hg := hu.Bpos
  have hp : 0 < (n:ℝ) := by positivity
  have hd := gap hxi
  have h₁ := (exitH_bounds (by omega : 0 < n-1) hxi).1
  have h₂ := (exitH_bounds (by omega : 0 < n) hxi).1
  have hH := hxi.1.trans_lt h₂
  have hh := hxi.1.trans_lt h₁
  have hgap := sub_pos.mpr h₁
  have hℓ := lt_of_lt_of_le (inv_pos.mpr hp)
    (ell_lower hn (show x ∈ Ioo (-1:ℝ) 1 from ⟨by linarith [hx.1],hxi.2⟩))
  have he : exitEll n x = a/b*E n x F G/F := by
    rw [exitEll,hl.mean,hu.mean,E]
    field_simp
  have hE : 0 < E n x F G := by
    rw [he] at hℓ
    exact pos_of_mul_pos_right ((div_pos_iff_of_pos_right hf).mp hℓ) (div_pos ha hb).le
  have hs : 0 < exitSlope n x := div_pos (kappaTwo_pos (by omega : 3 ≤ n) hxi) (mul_pos hH hgap)
  have hprod := mul_pos hgap (add_pos hℓ (mul_pos hh hs))
  have hden : (exitH (n-1) x-x)*(exitEll n x+exitH (n-1) x*exitSlope n x) =
      a/b*D n x F G/F := by
    rw [exitSlope,kappaTwo,mul_add,← mul_assoc, mul_comm (exitH (n-1) x-x) (exitH (n-1) x),
      mul_assoc (exitH (n-1) x),← div_div, mul_div_cancel₀ _ hgap.ne',he,hl.mean,hu.mean,D]
    field_simp
    ring
  rw [hden] at hprod
  have hD := pos_of_mul_pos_right ((div_pos_iff_of_pos_right hf).mp hprod) (div_pos ha hb).le
  have hge : exitH (n-1) x-x = (a-x*b)/b := by rw [hl.mean,sub_div,mul_div_cancel_right₀ _ hb.ne']
  refine ⟨hx,hl,hu,div_pos (exitI_pos _ hc) (exitI_pos _ (by norm_num)),hE,hD,
    (div_pos_iff_of_pos_right hb).mp (hge ▸ hgap),hge,he,?_,?_,?_⟩
  · rw [exitL,excess,hge,hl.mean,hu.mean]
    field_simp
  · rw [multiplier,hden,one_div,inv_div]
  · have hi := exitI_pos (n-1) hc
    have hj := exitI_pos (n-1) hxi.2
    have ht := exitI_pos (n-1) (by norm_num : (-1:ℝ) < 1)
    rw [exitPsi,T,hl.ratio]
    field_simp

/-- Pointwise realization: the same four scalars are used in every
quotient, so cancellation can be performed before enclosing the cell. -/
theorem Test.realize (hz : |z| ≤ 1) :
    ∃ ε δ η θ : ℝ,
      |ε| ≤ radius (((n-1:ℕ):ℝ)/2) (u₁ c v) ∧
      |δ| ≤ radius (((n-1:ℕ):ℝ)/2-1) (u₁ c v) ∧
      |η| ≤ radius ((n:ℝ)/2) (u₁ c v) ∧
      |θ| ≤ radius ((n:ℝ)/2-1) (u₁ c v) ∧
      Values n c (c+v*z)
        ((numerator (n-1) c v ε).eval z) ((denominator (n-1) c v δ).eval z)
        ((numerator n c v η).eval z) ((denominator n c v θ).eval z) := by
  have hn := h.dim
  obtain ⟨ε,δ,hε,hδ,hl⟩ := h.pair (by omega : 2 < n-1) (by omega) hz
  obtain ⟨η,θ,hη,hθ,hu⟩ := h.pair (by omega : 2 < n) le_rfl hz
  exact ⟨ε,δ,η,θ,hε,hδ,hη,hθ,values hn h.center.2 (h.mem hz) hl hu⟩

omit h in
/-- Polynomial numerator for the budget. `P` is the price numerator and
`p₀` its positive denominator. -/
theorem Values.budget {a b F G K P p₀ : ℝ} (w : Values n c x a b F G)
    (hK : 0 < K) (hp : 0 < p₀) :
    P/p₀/exitPsi n x-n+n*multiplier n x*exitH (n-1) x*(exitH (n-1) x/K-exitEll n x) =
      ((P*T n c*b-n*p₀)*K*D n x F G*b+n*p₀*a*(F-K*E n x F G))/(p₀*K*D n x F G*b) := by
  have ha := w.lower.Apos
  have hb := w.lower.Bpos
  have hf := w.upper.Apos
  have hd := w.Dpos
  have ht := w.Tpos
  rw [w.price,w.ell,w.mult,w.lower.mean]
  field_simp

end SphericalCovering.ChartSeries
end
