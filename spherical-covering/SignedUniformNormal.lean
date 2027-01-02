module

public import SignedUniform
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section
namespace SphericalCovering.SignedUniformNormal
open Real MeasureTheory Set SignedPerpLaw SignedTangent SignedIntensityBounds SignedUniform

/-! The normal comparison in the signed frame calculation. The unit
normalization is bounded by two consecutive elementary sphere volumes;
the small nonconstant density error is integrated by a polynomial
antiderivative, rather than bounded by its maximum at the cell edge. -/

variable {n j : ℕ} {x y u N d₁ d₂ d₃ : ℝ}

private def a (j : ℕ) := primitive j (-1)

private lemma a_step (j : ℕ) : a (j+2) = ((j:ℝ)+1)*a j/(j+2) := by
  have hp : 0 < ((j:ℝ)+3-2)/2 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  simp [a,primitive,f,rad,zero_rpow hp.ne']

private lemma a_product (j : ℕ) : ((j:ℝ)+1)*a j*a (j+1) = 2*π := by
  induction j with
  | zero => simp [a,primitive]; ring
  | succ j ih =>
    rw [a_step,Nat.cast_succ]
    have he : (j:ℝ)+1+1 = j+2 := by ring
    rw [he,← ih]
    field_simp

private lemma a_pos (hj : 2 ≤ j) : 0 < a j := by
  have hm : 2 < (j:ℝ)+1 := by exact_mod_cast (by omega : 2 < j+1)
  rw [a,primitive_eq hm (left_mem_Icc.mpr (by norm_num))]
  exact normalizer hm

private lemma a_anti (hj : 2 ≤ j) : a (j+1) ≤ a j := by
  have hm : 2 < (j:ℝ)+1 := by exact_mod_cast (by omega : 2 < j+1)
  have hk : 2 < ((j+1:ℕ):ℝ)+1 := by push_cast; linarith
  have hx : (-1:ℝ) ∈ Icc (-1:ℝ) 1 := left_mem_Icc.mpr (by norm_num)
  rw [a,a,primitive_eq hk hx,primitive_eq hm hx,q,q,sqrt_one]
  apply intervalIntegral.integral_mono_on (by norm_num) ((f_cont 1 hk).intervalIntegrable _ _)
    ((f_cont 1 hm).intervalIntegrable _ _)
  intro z hz
  have hp : 0 ≤ 1-z^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hz.1) (sub_nonneg.mpr hz.2)]
  unfold f rad
  rcases hp.eq_or_lt with hp|hp
  · rw [← hp,zero_rpow (by linarith : (((j+1:ℕ):ℝ)+1-2)/2 ≠ 0),
      zero_rpow (by linarith : ((j:ℝ)+1-2)/2 ≠ 0)]
  exact rpow_le_rpow_of_exponent_ge hp (sub_le_self _ (sq_nonneg _)) (by push_cast; linarith)

private lemma normal_left (hj : 2 ≤ j) : 2*π ≤ ((j:ℝ)+1)*(a j)^2 := by
  rw [← a_product j,pow_two,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (a_anti hj) (mul_nonneg (by positivity) (a_pos hj).le)

private lemma normal_right (hj : 3 ≤ j) : (j:ℝ)*(a j)^2 ≤ 2*π := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [← a_product k,Nat.cast_succ,pow_two,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (a_anti (by omega))
    (by positivity)) (a_pos (by omega)).le

private lemma linear_upper {m : ℝ} (hm : 0 < m) (hj : 2 ≤ j)
    (hb : (j:ℝ)+1 = m-2) :
    √(2*π) ≤ (1-1/m)*√m*a j := by
  have hj' : (2:ℝ) ≤ j := by exact_mod_cast hj
  have ha := a_pos hj
  have hp : 0 < 1-1/m := sub_pos.mpr ((div_lt_one hm).mpr (by linarith))
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [sq_sqrt (by positivity),mul_pow,mul_pow,sq_sqrt hm.le]
  refine (normal_left hj).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  rw [hb]
  field_simp
  nlinarith

/-- Pure scalar inequalities on the two fixed rows of the frame table. -/
structure Row (N u d₁ d₂ d₃ : ℝ) : Prop where
  base : 6 < N
  height : 0 < u
  small : u^2 ≤ 4
  positive : 0 ≤ 1-d₁/N
  lower : 1-d₁/N ≤ √(1-3/N)
  quartic : 0 ≤ d₂
  quartic_le : d₂ ≤ (1-4/N)/4
  increasing : d₂*u^2 ≤ 1
  exponential : exp (2*u^2/N) ≤ d₃
  average : d₃*(2*u^2/3-d₂*u^4/5) ≤ 1

variable (w : Row N u d₁ d₂ d₃)
include w

private lemma d3_pos : 0 < d₃ := (exp_pos _).trans_le w.exponential
private lemma Npos : 0 < N := by linarith [w.base]

omit w in
private lemma log_upper (hx : 0 ≤ x) (hx' : x < 1) : log (1-x) ≤ -x-x^2/2 := by
  let g := fun y : ℝ => log (1-y)+y+y^2/2
  have hd (y : ℝ) (hy : y ∈ Icc 0 x) : HasDerivAt g (-y^2/(1-y)) y := by
    have hp := sub_pos.mpr (hy.2.trans_lt hx')
    have hi := hasDerivAt_id' y
    refine ((((hi.const_sub 1).log hp.ne').fun_add hi).fun_add ((hi.pow 2).div_const 2)).congr_deriv ?_
    field_simp
    ring
  have hm : AntitoneOn g (Icc 0 x) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt)
    intro y hy
    rw [(hd y (interior_subset hy)).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (sub_nonneg.mpr ((interior_subset hy).2.trans hx'.le))
  have hh := hm (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx
  rw [show g 0 = 0 by simp [g]] at hh
  unfold g at hh
  linarith only [hh]

private def bump (d₂ x : ℝ) := 2*x^2-d₂*x^4
private def correction (d₂ d₃ x : ℝ) := d₃*(2*x^3/3-d₂*x^5/5)-x

private lemma correction_le (hx : x ∈ Icc 0 u) : correction d₂ d₃ x ≤ 0 := by
  have hh := pow_le_pow_left₀ hx.1 hx.2 2
  have hd := w.quartic
  have hi := (mul_le_mul_of_nonneg_left hh hd).trans w.increasing
  have hb : 0 ≤ 2/3-d₂*(u^2+x^2)/5 := by linarith only [hi,w.increasing]
  have hs : 2*x^2/3-d₂*x^4/5 ≤ 2*u^2/3-d₂*u^4/5 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hh) hb]
  have he := (mul_le_mul_of_nonneg_left hs (d3_pos w).le).trans w.average
  unfold correction
  linarith only [mul_le_mul_of_nonneg_right he hx.1]

variable (hn : N ≤ n)
include hn

private lemma npos : 0 < (n:ℝ) := (Npos w).trans_le hn
private lemma nhigh : 6 < (n:ℝ) := w.base.trans_le hn

private lemma large : 3 < ((n-1:ℕ):ℝ) := by
  have h : 6 < n := by exact_mod_cast nhigh w hn
  exact_mod_cast (by omega : 3 < n-1)

private lemma cast_prev : ((n-1:ℕ):ℝ) = n-1 := by
  have h : 6 < n := by exact_mod_cast nhigh w hn
  rw [Nat.cast_sub (by omega),Nat.cast_one]

private lemma x_bound (hx : x ∈ Icc 0 u) : x^2 < (n:ℝ) :=
  ((pow_le_pow_left₀ hx.1 hx.2 2).trans w.small).trans_lt (by linarith [nhigh w hn])

private lemma rad_pos' (hx : x ∈ Icc 0 u) : 0 < 1-x^2/(n:ℝ) :=
  sub_pos.mpr ((div_lt_one (npos w hn)).mpr (x_bound w hn hx))

private lemma ratio_log (hx : x ∈ Icc 0 u) :
    let v := ((n:ℝ)-4)/2*log (1-x^2/n)+x^2/2
    0 ≤ v ∧ v ≤ bump d₂ x/n := by
  have hp := npos w hn
  have hv := rad_pos' w hn hx
  have he : 0 < ((n:ℝ)-4)/2 := by linarith [nhigh w hn]
  have hs := (pow_le_pow_left₀ hx.1 hx.2 2).trans w.small
  constructor
  · have hl := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hv) he.le
    refine le_trans ?_ (add_le_add_left hl (x^2/2))
    have hxx := sub_pos.mpr (x_bound w hn hx)
    rw [show (1-x^2/(n:ℝ))⁻¹ = n/(n-x^2) by field_simp]
    field_simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg x)]
  have hu := log_upper (div_nonneg (sq_nonneg _) hp.le) (sub_pos.mp hv)
  refine le_trans (add_le_add_left (mul_le_mul_of_nonneg_left hu he.le) (x^2/2)) ?_
  have hd : d₂ ≤ (1-4/(n:ℝ))/4 := w.quartic_le.trans (by
    have := Npos w
    gcongr)
  have hb := mul_le_mul_of_nonneg_right hd (show 0 ≤ x^4 by positivity)
  unfold bump
  field_simp at hb ⊢
  linarith only [hb]

private lemma ratio_exp (hx : x ∈ Icc 0 u) :
    let v := ((n:ℝ)-4)/2*log (1-x^2/n)+x^2/2
    1 ≤ exp v ∧ exp v ≤ 1+d₃*bump d₂ x/n := by
  intro v
  obtain ⟨hl,hu⟩ := ratio_log w hn hx
  change 0 ≤ v at hl
  change v ≤ bump d₂ x/n at hu
  have hp := npos w hn
  have hN := Npos w
  have he : exp v ≤ d₃ := by
    refine le_trans (exp_le_exp.mpr (hu.trans ?_)) w.exponential
    refine le_trans (div_le_div_of_nonneg_right ?_ hp.le)
      (div_le_div_of_nonneg_left (by positivity) hN hn)
    unfold bump
    linarith only [pow_le_pow_left₀ hx.1 hx.2 2,mul_nonneg w.quartic (show 0 ≤ x^4 by positivity)]
  have hs := mul_le_mul_of_nonneg_left (add_one_le_exp (-v)) (exp_pos v).le
  rw [← exp_add,add_neg_cancel,exp_zero] at hs
  exact ⟨one_le_exp_iff.mpr hl,by
    rw [mul_div_assoc]
    linarith only [hs,mul_le_mul he hu hl (d3_pos w).le]⟩

def φ (x : ℝ) := exp (-x^2/2)/√(2*π)
def Q (y : ℝ) := 1/2 - ∫ x in 0..y, φ x

private def density (n : ℕ) (x : ℝ) :=
  f 1 (((n-3:ℕ):ℝ)+1) (x/√(n:ℝ))/(√(n:ℝ)*a (n-3))

private lemma j_cast : ((n-3:ℕ):ℝ) = n-3 := by
  have h : 6 < n := by exact_mod_cast nhigh w hn
  rw [Nat.cast_sub (by omega),Nat.cast_ofNat]

private lemma normal_bounds :
    1-d₁/N ≤ √(2*π)/(√(n:ℝ)*a (n-3)) ∧
    √(2*π)/(√(n:ℝ)*a (n-3)) ≤ 1-1/(n:ℝ) := by
  have h : 6 < n := by exact_mod_cast nhigh w hn
  have hj : 3 ≤ n-3 := by omega
  have ha := a_pos (by omega : 2 ≤ n-3)
  have hp := npos w hn
  have hN := Npos w
  constructor
  · refine w.lower.trans (le_trans (b := √(1-3/(n:ℝ))) (by gcongr) ?_)
    rw [le_div_iff₀ (by positivity)]
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    have hs : 0 ≤ 1-3/(n:ℝ) := sub_nonneg.mpr ((div_le_one hp).mpr (by linarith [nhigh w hn]))
    rw [mul_pow,sq_sqrt hs,mul_pow,sq_sqrt hp.le,sq_sqrt (by positivity),← mul_assoc]
    convert normal_right hj using 2
    rw [j_cast w hn]
    field_simp
  rw [div_le_iff₀ (by positivity),← mul_assoc]
  exact linear_upper hp (by omega) (by rw [j_cast w hn]; ring)

private lemma density_eq (hx : x ∈ Icc 0 u) :
    density n x = √(2*π)/(√(n:ℝ)*a (n-3))*φ x*
      exp (((n:ℝ)-4)/2*log (1-x^2/n)+x^2/2) := by
  have hp := npos w hn
  have hv := rad_pos' w hn hx
  rw [density,f,rad,div_pow,sq_sqrt hp.le,j_cast w hn,
    show ((n:ℝ)-3+1-2)/2 = (n-4)/2 by ring,Real.rpow_def_of_pos hv,φ,
    exp_add,mul_comm (log _),neg_div,exp_neg]
  have ha := a_pos (show 2 ≤ n-3 from by
    have h : 6 < n := by exact_mod_cast nhigh w hn
    omega)
  field_simp

omit hn w in
private lemma phi_pos (x : ℝ) : 0 < φ x := by unfold φ; positivity

private lemma density_bounds (hx : x ∈ Icc 0 u) :
    (1-d₁/N)*φ x ≤ density n x ∧
    density n x ≤ φ x + (d₃*bump d₂ x-1)*φ x/n := by
  have hp := npos w hn
  have hφ := phi_pos x
  obtain ⟨hl,hu⟩ := normal_bounds w hn
  obtain ⟨he,he'⟩ := ratio_exp w hn hx
  rw [density_eq w hn hx]
  have ha := w.positive.trans hl
  constructor
  · exact (mul_le_mul_of_nonneg_right hl hφ.le).trans
      (le_mul_of_one_le_right (mul_nonneg ha hφ.le) he)
  have hh := mul_le_mul (mul_le_mul_of_nonneg_right hu hφ.le) he'
    ((zero_le_one.trans he)) (mul_nonneg (ha.trans hu) hφ.le)
  refine hh.trans ?_
  have hpos : 0 ≤ d₃*bump d₂ x := by
    have hh' : 0 ≤ d₃*bump d₂ x/n := by linarith only [he,he']
    rwa [le_div_iff₀ hp,zero_mul] at hh'
  field_simp
  linarith only [hpos]

private lemma int_density (hy : y ∈ Icc 0 u) :
    (∫ x in 0..y, density n x) = 1/2-cap (n-1) (y/√(n:ℝ)) := by
  have h : 6 < n := by exact_mod_cast nhigh w hn
  have hp := npos w hn
  have hj : 2 < ((n-3:ℕ):ℝ)+1 := by rw [j_cast w hn]; linarith [nhigh w hn]
  have hc : Continuous (density n) := by
    have hf := f_cont 1 hj
    unfold density
    fun_prop
  have ht (z : ℝ) (hz : z ∈ Icc 0 y) : z/√(n:ℝ) ∈ Ioo (-1:ℝ) 1 := by
    have hz' := hz.1
    have hl := x_bound w hn (show z ∈ Icc 0 u from ⟨hz.1,hz.2.trans hy.2⟩)
    exact ⟨lt_of_lt_of_le (by norm_num) (by positivity : 0 ≤ z/√(n:ℝ)),
      (div_lt_one (by positivity)).mpr (Real.lt_sqrt_of_sq_lt hl)⟩
  let F := fun z : ℝ => -primitive (n-3) (z/√(n:ℝ))/a (n-3)
  have hd (z : ℝ) (hz : z ∈ uIcc 0 y) : HasDerivAt F (density n z) z := by
    rw [uIcc_of_le hy.1] at hz
    refine ((((primitive_deriv _ (ht z hz)).comp z
      ((hasDerivAt_id' z).div_const √(n:ℝ))).neg).div_const (a (n-3))).congr_deriv ?_
    unfold density
    ring
  have ha := a_pos (show 2 ≤ n-3 from by omega)
  have hm := ht y (right_mem_Icc.mpr hy.1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _),cap,
    show n-1-2 = n-3 by omega,max_eq_right hm.1.le,min_eq_right hm.2.le]
  unfold F
  rw [zero_div,primitive_half]
  unfold a at ha ⊢
  field_simp
  ring

omit hn w in
private lemma phi_diff (x : ℝ) : HasDerivAt φ (-(x*φ x)) x := by
  refine (((((hasDerivAt_id' x).pow 2).neg.div_const 2).exp).div_const √(2*π)).congr_deriv ?_
  unfold φ
  simp only [Pi.neg_apply,Pi.pow_apply]
  ring

omit hn in
private lemma int_corr (hy : y ∈ Icc 0 u) :
    (∫ x in 0..y, (d₃*bump d₂ x-1)*φ x) ≤ 0 := by
  let g := fun x => correction d₂ d₃ x*φ x
  let dg := fun x => (d₃*bump d₂ x-1)*φ x + correction d₂ d₃ x * (-(x*φ x))
  have hd (x : ℝ) : HasDerivAt g (dg x) x := by
    have hi := hasDerivAt_id' x
    refine (((((((hi.pow 3).const_mul 2).div_const 3).fun_sub
      (((hi.pow 5).const_mul d₂).div_const 5)).const_mul d₃).fun_sub hi).fun_mul
      (phi_diff x)).congr_deriv ?_
    unfold dg correction bump
    simp only [Pi.pow_apply]
    ring
  have hφ : Continuous φ := continuous_iff_continuousAt.mpr fun x => (phi_diff x).continuousAt
  have hc : Continuous dg := by unfold dg correction bump; fun_prop
  have hh : Continuous (fun x => (d₃*bump d₂ x-1)*φ x) := by unfold bump; fun_prop
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := y)
    (fun x _ => hd x) (hc.intervalIntegrable _ _)
  refine le_trans (intervalIntegral.integral_mono_on hy.1 (hh.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _) ?_) ?_
  · intro x hx
    have hp := correction_le w (show x ∈ Icc 0 u from ⟨hx.1,hx.2.trans hy.2⟩)
    exact le_add_of_nonneg_right (mul_nonneg_of_nonpos_of_nonpos hp
      (neg_nonpos.mpr (mul_nonneg hx.1 (phi_pos x).le)))
  rw [he,show g 0 = 0 by simp [g,correction],sub_zero]
  exact mul_nonpos_of_nonpos_of_nonneg (correction_le w hy) (phi_pos y).le

theorem compare (hy : y ∈ Icc 0 u) :
    Q y ≤ cap (n-1) (y/√(n:ℝ)) ∧
    (1-d₁/N)*(1/2-Q y) ≤ 1/2-cap (n-1) (y/√(n:ℝ)) := by
  have hp := npos w hn
  have hj : 2 < ((n-3:ℕ):ℝ)+1 := by rw [j_cast w hn]; linarith [nhigh w hn]
  have hc : Continuous (density n) := by
    have hf := f_cont 1 hj
    unfold density
    fun_prop
  have hφ : Continuous φ := continuous_iff_continuousAt.mpr fun x => (phi_diff x).continuousAt
  have hb : Continuous (fun x => (d₃*bump d₂ x-1)*φ x) := by unfold bump; fun_prop
  have hδ : Continuous (fun x => (d₃*bump d₂ x-1)*φ x/n) := hb.div_const n
  have hh (x : ℝ) (hx : x ∈ Icc 0 y) : x ∈ Icc 0 u := ⟨hx.1,hx.2.trans hy.2⟩
  rw [Q,sub_sub_cancel,← int_density w hn hy]
  constructor
  · have hi := intervalIntegral.integral_mono_on (μ := volume) hy.1 (hc.intervalIntegrable _ _)
      ((hφ.fun_add hδ).intervalIntegrable _ _)
      (fun z hz => (density_bounds w hn (hh z hz)).2)
    rw [intervalIntegral.integral_add (hφ.intervalIntegrable _ _) (hδ.intervalIntegrable _ _),
      intervalIntegral.integral_div,int_density w hn hy] at hi
    linarith only [hi,div_nonpos_of_nonpos_of_nonneg (int_corr w hy) hp.le]
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hy.1 ((continuous_const.fun_mul hφ).intervalIntegrable _ _)
    (hc.intervalIntegrable _ _) (fun z hz => (density_bounds w hn (hh z hz)).1)

omit hn w

private lemma exp_upper {x y : ℝ} (hy : 0 < y) (h : 1 ≤ y*(1-x)) :
    exp x ≤ y := by
  rw [← neg_neg x,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp (-x)]) hy.le)

/-- Constants for the two Gaussian comparisons in the frame tables. -/
theorem rowA : Row 400 1.25 1.51 0.247 1.008 := by
  constructor
  all_goals first
    | apply exp_upper <;> norm_num
    | apply (Real.le_sqrt (by norm_num) (by norm_num)).mpr; norm_num
    | norm_num

theorem rowB : Row 200 1.275 1.52 0.245 1.02 := by
  constructor
  all_goals first
    | apply exp_upper <;> norm_num
    | apply (Real.le_sqrt (by norm_num) (by norm_num)).mpr; norm_num
    | norm_num

private lemma Q_anti : Antitone Q := by
  have hc : Continuous φ := continuous_iff_continuousAt.mpr fun z => (phi_diff z).continuousAt
  intro x y h
  unfold Q
  refine sub_le_sub_left ?_ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 x)
    (hc.intervalIntegrable x y)]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg h fun z _ => (phi_pos z).le)

variable {B e L R P z z' : ℝ}

private lemma U_bounds (hB : 0 ≤ B) (he : 0 ≤ e) (hz : z ∈ Icc (0:ℝ) 1) :
    0 ≤ U B e z ∧ U B e z ≤ √B*(1-z)/2 := by
  have hz' := hz.1
  have h₀ := sub_nonneg.mpr hz.2
  have h₁ : 1 ≤ √(1+B*e) := by rw [Real.one_le_sqrt]; exact le_add_of_nonneg_right (by positivity)
  have h₂ : 1 ≤ √(1+B*e*z) := by rw [Real.one_le_sqrt]; exact le_add_of_nonneg_right (by positivity)
  exact ⟨by unfold U; positivity,div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)⟩

private lemma U_anti (hB : 0 ≤ B) (he : 0 ≤ e) (hz : z ∈ Icc (0:ℝ) 1) (hR : e ≤ R) :
    U B R z ≤ U B e z := by
  have hz' := hz.1
  have h₀ := sub_nonneg.mpr hz.2
  unfold U
  gcongr

include w hn

private lemma argument_range (hB : 0 < B) (hb : B < N) (hu : √B/2 ≤ u)
    (he : 0 ≤ e) (hz : z ∈ Icc (0:ℝ) 1) :
    U B e z / √(attenuation n B z) ∈ Icc 0 u := by
  obtain ⟨h₀,h₁⟩ := U_bounds hB.le he hz
  have hp := npos w hn
  have hd := hb.trans_le hn
  have hr := mul_le_of_le_one_right hB.le hz.2
  have hs : 0 < attenuation n B z :=
    sub_pos.mpr ((div_lt_one hp).mpr (hr.trans_lt hd))
  have hh : 1-z ≤ √(attenuation n B z) := by
    apply Real.le_sqrt_of_sq_le
    unfold attenuation
    have hl : B*z/n ≤ z := by
      rw [div_le_iff₀ hp,mul_comm]
      exact mul_le_mul_of_nonneg_left hd.le hz.1
    nlinarith only [hl,mul_nonneg hz.1 (sub_nonneg.mpr hz.2)]
  exact ⟨div_nonneg h₀ (sqrt_nonneg _),le_trans ((div_le_iff₀ (sqrt_pos.mpr hs)).mpr
    (h₁.trans (by linarith only [mul_le_mul_of_nonneg_left hh (sqrt_nonneg B)]))) hu⟩

def corr (P N d₁ B L R z z' : ℝ) :=
  min ((1-P)*Q (U B L z/√(1-B*z'/N))) (P*(1-d₁/N)*(1/2-Q (U B R z')))

/-- The scalar row bounds imply both diagonal correlation tests, with
one common pair of Gaussian arguments for all dimensions and all ℓ. -/
theorem corr_bounds (hP : P ∈ Icc (0:ℝ) 1) (hB : 0 < B) (hb : B < N) (hu : √B/2 ≤ u)
    (hL : 0 ≤ L) (he : L ≤ e) (hR : e ≤ R)
    (hz : z ∈ Icc (0:ℝ) 1) (hz' : z' ∈ Icc (0:ℝ) 1) (hzz : z ≤ z') :
    corr P N d₁ B L R z z' ≤ (1-P)*cap (n-1) (argument n B e z) ∧
    corr P N d₁ B L R z z' ≤ P*(1/2-cap (n-1) (argument n B e z')) := by
  have hp := npos w hn
  have hN := Npos w
  have he₀ := hL.trans he
  have hx := (compare w hn (argument_range w hn hB hb hu he₀ hz)).1
  have hy := (compare w hn (argument_range w hn hB hb hu he₀ hz')).2
  have hl := (U_bounds hB.le hL hz).1
  have hr := (U_bounds hB.le he₀ hz').1
  unfold corr argument
  have hd (t : ℝ) : U B e t / (√(n:ℝ)*√(attenuation n B t)) =
      U B e t / √(attenuation n B t) / √(n:ℝ) := by ring
  rw [hd z,hd z']
  constructor
  · refine (min_le_left _ _).trans (mul_le_mul_of_nonneg_left
      ((Q_anti ?_).trans hx) (sub_nonneg.mpr hP.2))
    have hδ : 0 < 1-B*z'/N := sub_pos.mpr ((div_lt_one hN).mpr
      ((mul_le_of_le_one_right hB.le hz'.2).trans_lt hb))
    have hz₀ := hz.1
    unfold attenuation
    have hz₁ := hz'.1
    refine (div_le_div_of_nonneg_right (U_anti hB.le hL hz he) (sqrt_nonneg _)).trans
      (div_le_div_of_nonneg_left hl (sqrt_pos.mpr hδ) ?_)
    gcongr
  refine (min_le_right _ _).trans ?_
  rw [mul_assoc P]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
    (sub_le_sub_left (Q_anti ?_) _) w.positive).trans hy) hP.1
  refine (U_anti hB.le he₀ hz' hR).trans ?_
  have hs : 0 < attenuation n B z' :=
    sub_pos.mpr ((div_lt_one hp).mpr
      ((mul_le_of_le_one_right hB.le hz'.2).trans_lt (hb.trans_le hn)))
  rw [le_div_iff₀ (sqrt_pos.mpr hs)]
  exact mul_le_of_le_one_right hr (sqrt_le_one.mpr (sub_le_self _
    (div_nonneg (mul_nonneg hB.le hz'.1) hp.le)))

omit w hn

/-! Bounds for the two deletion coefficients. The same Wallis inequality
used for the Gaussian comparison applies, but the exponent is one less. -/

private lemma peak_exp {j : ℝ} (hj : 1 < j) :
    exp ((j-1)*log (1-1/j)) * (1-1/j)*exp 1 ≤ 1 := by
  have hp : 0 < j := by linarith
  have hx : 0 < 1-1/j := sub_pos.mpr ((div_lt_one hp).mpr hj)
  have hs : (j-1)*log (1-1/j) ≤ -1+1/j := by
    have he := log_le_sub_one_of_pos hx
    have he' := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hj.le)
    refine he'.trans (le_of_eq ?_)
    field_simp
    ring
  calc
    _ ≤ exp (-1+1/j) * exp (-1/j) * exp 1 := by
      have h : 1-1/j ≤ exp (-1/j) := by
        rw [neg_div]
        linarith only [add_one_le_exp (-(1/j))]
      gcongr
    _ = 1 := by rw [← exp_add,← exp_add,show -1+1/j+-1/j+1 = 0 by ring,exp_zero]

private lemma peak_small (hn : 6 < (n:ℝ)) :
    (peak n*pdf (n-2) (peak n))^2 * (2*π*exp 1)*((n:ℝ)-4-1) ≤ (n:ℝ)-4+1 := by
  have hn' : 6 < n := by exact_mod_cast hn
  let j := n-4
  have hj : 2 ≤ j := by unfold j; omega
  have hc : (j:ℝ) = n-4 := by unfold j; rw [Nat.cast_sub (by omega),Nat.cast_ofNat]
  have hh : ((n-2:ℕ):ℝ)-1 = j+1 := by rw [Nat.cast_sub (by omega),Nat.cast_ofNat,hc]; ring
  have hs : 1 < (j:ℝ) := by rw [hc]; linarith
  have hp : 0 < (j:ℝ) := by linarith
  have ha := a_pos hj
  have hx : 0 < 1-1/(j:ℝ) := sub_pos.mpr ((div_lt_one hp).mpr hs)
  have hf : (f 1 ((j:ℝ)+1) (peak n))^2 = exp ((j-1:ℝ)*log (1-1/j)) := by
    rw [f,rad,peak,← hc,sq_sqrt (by positivity),Real.rpow_def_of_pos hx,← exp_nat_mul]
    push_cast
    congr 1
    ring
  rw [SignedIntensityBounds.pdf,hh,show n-2-2 = j by unfold j; omega,← hc,mul_pow,div_pow,hf,
    peak,← hc,sq_sqrt (by positivity)]
  change 1/(j:ℝ)*(exp _/(a j)^2) * _ * _ ≤ _
  have hu := mul_le_mul_of_nonneg_right (peak_exp hs) (show 0 ≤ 2*π by positivity)
  have hl := normal_left hj
  field_simp at hu ⊢
  linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ 2*π by positivity),
    mul_le_mul_of_nonneg_left hl hp.le]

private lemma peak_bound (hn : 200 ≤ (n:ℝ)) {D : ℝ} (hd : 0 ≤ D)
    (hs : (n:ℝ)-4+1 ≤ D^2*17*((n:ℝ)-4-1)) :
    peak n * pdf (n-2) (peak n) ≤ D := by
  have he : 17 ≤ 2*π*exp 1 := by
    have h := mul_le_mul Real.pi_gt_d2.le Real.exp_one_gt_d9.le (by norm_num) Real.pi_pos.le
    linarith
  have hh : 0 < (n:ℝ)-4-1 := by linarith
  have hi := peak_small (by linarith : 6 < (n:ℝ))
  apply le_of_sq_le_sq _ hd
  apply le_of_mul_le_mul_right _ (show 0 < 17*((n:ℝ)-4-1) by positivity)
  rw [← mul_assoc,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (sq_nonneg _)) hh.le).trans
    (hi.trans hs)

private lemma peak_pair {D : ℝ} (hn : 200 ≤ (n:ℝ)) (hd : 0 ≤ D)
    (hs : (n:ℝ)-4+1 ≤ D^2*17*((n:ℝ)-4-1))
    (hs' : ((n:ℝ)+1)-4+1 ≤ D^2*17*((n:ℝ)+1-4-1)) :
    pairCoeff n ≤ D/((n:ℝ)-4) ∧ transversePeak n ≤ D := by
  constructor
  · exact div_le_div_of_nonneg_right (peak_bound hn hd hs) (by linarith)
  rw [transversePeak,pairCoeff,Nat.cast_succ,
    show (n:ℝ)+1-4 = n-3 by ring,mul_div_cancel₀ _ (by linarith : (n:ℝ)-3 ≠ 0)]
  exact peak_bound (by push_cast; linarith) hd (by push_cast; exact hs')

theorem peakA (hn : 400 ≤ (n:ℝ)) :
    pairCoeff n ≤ 0.244/((n:ℝ)-4) ∧ transversePeak n ≤ 0.244 :=
  peak_pair (by linarith) (by norm_num) (by linarith) (by linarith)

theorem peakB (hn : 200 ≤ (n:ℝ)) :
    pairCoeff n ≤ 0.246/((n:ℝ)-4) ∧ transversePeak n ≤ 0.246 :=
  peak_pair hn (by norm_num) (by linarith) (by linarith)

def lowerCorr (m : Mesh 0 1) (P N d₁ B L R : ℝ) (i : ℕ) :=
  max 0 (corr P N d₁ B L R (m.node i) (m.node (i+1)))

lemma mesh_range {m : Mesh 0 1} {i : ℕ} (hi : i < m.size) :
    m.node i ∈ Icc (0:ℝ) 1 ∧ m.node (i+1) ∈ Icc (0:ℝ) 1 := by
  have hl := m.left.symm.le.trans (m.mono (Nat.zero_le i))
  have hr := (m.mono hi).trans m.right.le
  have hm := m.mono (Nat.le_succ i)
  exact ⟨⟨hl,hm.trans hr⟩,hl.trans hm,hr⟩

include w hn

theorem mesh_corr {m : Mesh 0 1} (hP : P ∈ Icc (0:ℝ) 1) (hB : 0 < B)
    (hb : B < N) (hu : √B/2 ≤ u) (hL : 0 ≤ L) (he : L ≤ e) (hR : e ≤ R) :
    ∀ i < m.size, 0 ≤ lowerCorr m P N d₁ B L R i ∧
      lowerCorr m P N d₁ B L R i ≤ (1-P)*cap (n-1) (argument n B e (m.node i)) ∧
      lowerCorr m P N d₁ B L R i ≤ P*(1/2-cap (n-1) (argument n B e (m.node (i+1)))) := by
  intro i hi
  obtain ⟨hz,hz'⟩ := mesh_range hi
  obtain ⟨hl,hr⟩ := corr_bounds w hn hP hB hb hu hL he hR hz hz' (m.mono (Nat.le_succ i))
  have hx := (U_bounds hB.le (hL.trans he) hz').1
  have h₀ : 0 ≤ argument n B e (m.node (i+1)) :=
    div_nonneg hx (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
  have hh := (cap_anti (large w hn) h₀).trans_eq (cap_zero (large w hn))
  exact ⟨le_max_left _ _,max_le (mul_nonneg (sub_nonneg.mpr hP.2)
    (cap_nonneg (large w hn) _)) hl,max_le (mul_nonneg hP.1 (sub_nonneg.mpr hh)) hr⟩

omit hn w

theorem power_positive (hN : 200 ≤ N) (hy : y ∈ Icc (0:ℝ) 7) : 0 ≤ lowerPower N y := by
  have hn' : 0 < N := by linarith
  have hy₀ := hy.1
  have hy₁ := hy.2
  have hδ : 0 < 1-y/N := sub_pos.mpr ((div_lt_one hn').mpr (by linarith))
  unfold lowerPower slack
  refine mul_nonneg (exp_pos _).le (sub_nonneg.mpr ?_)
  refine le_trans (b := ((7:ℝ)/2+(1+1/200)*7^2/(4*(1-7/200)))/200) ?_ (by norm_num)
  gcongr

def uniformSum (m : Mesh 0 1) (a P N d₁ B L R : ℝ) :=
  lowerSum m a B R (fun i => lowerPower N (B*m.node (i+1))) (lowerCorr m P N d₁ B L R)

/-- The clipping and trace constants use the tilted-mean ratio. -/
def tilt (n : ℕ) (t K : ℝ) := (((n:ℝ)-1)^2*K/(n*(K-1)))*t^2

open SignedIntensity

/-- A signed frame test using only a fixed Gaussian sum on the unit
interval and scalar inequalities. In particular it does not require
dimension-dependent mesh evaluation or spherical probability bounds. -/
def frame {t d h l r a K T R₀ penalty Rf hf Jf Lc Cf Tf : ℝ}
    (m : Mesh 0 1) (w : Row N u d₁ d₂ d₃) (hN : 200 ≤ N) (hn : N ≤ n)
    (z : Parameters d t h a P l r) (st : Strip n t h B e)
    (hT : T ∈ band n) (he : t = T/√(n:ℝ)) (hk : 1 < K) (hroot : H n T = K*SignedTangent.L n T)
    (hB : B ≤ 7) (hu : √B/2 ≤ u) (hL : 0 ≤ L) (hl : L ≤ e) (hr : e ≤ R)
    (hRf : 1 ≤ Rf) (hRf' : Rf ≤ weight d t)
    (hhf : 0 ≤ hf) (hhf' : hf ≤ ((n:ℝ)-1)^2*K/(n^2*(K-1)))
    (hsgn : 0 ≤ l^2-r^2/((n:ℝ)-1))
    (hJ : Jf ≤ Rf*hf*B/2*uniformSum m a P N d₁ B L R)
    (hLc : Lbound n d t h (tilt n t K) ≤ Lc)
    (hCf : Cbound n d t h r ≤ Cf)
    (hTf : Tbound n d l r (tilt n t K) ≤ Tf)
    (hbalance : (1+a)*n*R₀ ≤ n*Jf-((1-P)*Tf+Cf+a*Lc))
    (hprice : 1-P+a ≤ (1+a)*penalty) :
    SignedFrame.Test n d t R₀ penalty := by
  have hb : B < N := by linarith
  have hE (i : ℕ) (hi : i < m.size) : 0 ≤ lowerPower N (B*m.node (i+1)) := by
    have hh := (mesh_range hi).2
    exact power_positive hN ⟨mul_nonneg st.positive.le hh.1,
      (mul_le_of_le_one_right st.positive.le hh.2).trans hB⟩
  let c : SignedUniform.Check n d t h l r a P K B e R₀ penalty :=
    ⟨m,lowerCorr m P N d₁ B L R,N,R,Rf,hf,Jf,Lc,Cf,Tf,hb,hn,hr,hRf,hRf',hhf,hhf',
      hsgn,hE,mesh_corr w hn (Ioo_subset_Icc_self z.prob) st.positive hb hu hL hl hr,
      hJ,hLc,hCf,hTf,hbalance,hprice⟩
  exact c.frame (w.base.trans_le hn) z st hT he hk hroot

end SphericalCovering.SignedUniformNormal
