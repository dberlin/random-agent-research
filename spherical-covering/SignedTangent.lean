module

public import ChartConcentration
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section

noncomputable section
namespace SphericalCovering.SignedTangent
open MeasureTheory Real Set Filter

/-! We omit the common density normalizer. The sphere uses `m = n-1`,
while the square-root tilt uses `m = n`, with the same squared radius `n`. -/

def band (n : ℝ) := Ioo (-√n) (√n)
def rad (n x : ℝ) := n-x^2
def f (n m x : ℝ) := rad n x ^ ((m-2)/2)
def q (n m x : ℝ) := ∫ z in x..√n, f n m z
def J (n m x : ℝ) := rad n x * f n m x / m
def A (n m x : ℝ) := J n m x - x*q n m x
def B (n m x : ℝ) := (n*q n m x + m*x*J n m x)/(m+1) - 2*x*J n m x + x^2*q n m x
def R (n m x : ℝ) := q n m x / J n m x

variable {n m x y t : ℝ}

private lemma rise {g : ℝ → ℝ} (h : x ≤ y) (hc : ContinuousOn g (Icc x y))
    (hd : ∀ z ∈ Ioo x y, ∃ d, HasDerivAt g d z ∧ 0 ≤ d) : g x ≤ g y := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc x y) hc _ _ (left_mem_Icc.mpr h)
    (right_mem_Icc.mpr h) h
  · rw [interior_Icc]
    intro z hz
    obtain ⟨_,hd',_⟩ := hd z hz
    exact hd'.differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro z hz
    obtain ⟨_,hd',hp⟩ := hd z hz
    rwa [hd'.deriv]

private lemma up {g : ℝ → ℝ} (hx : x ∈ band n) (hy : y ∈ band n) (h : x ≤ y)
    (hd : ∀ z ∈ Icc x y, ∃ d, HasDerivAt g d z ∧ 0 ≤ d) : g x ≤ g y := by
  have _ := hx.1.trans_le h
  have _ := h.trans_lt hy.2
  apply rise h
  · intro z hz
    obtain ⟨_,hd',_⟩ := hd z hz
    exact hd'.continuousAt.continuousWithinAt
  exact fun z hz => hd z (Ioo_subset_Icc_self hz)

private lemma mid (hx : x ∈ band n) (hy : y ∈ band n) {z : ℝ} (hz : z ∈ Icc x y) :
    z ∈ band n := ⟨hx.1.trans_le hz.1, hz.2.trans_lt hy.2⟩

private lemma inside (hx : x ∈ band n) {z : ℝ} (hz : z ∈ Ioo x (√n)) :
    z ∈ band n := ⟨hx.1.trans hz.1,hz.2⟩

lemma rad_pos (hn : 0 < n) (hx : x ∈ band n) : 0 < rad n x := by
  unfold rad
  nlinarith [sq_sqrt hn.le, mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hx.1)]

lemma f_pos (hn : 0 < n) (hx : x ∈ band n) : 0 < f n m x :=
  rpow_pos_of_pos (rad_pos hn hx) _

lemma J_pos (hn : 0 < n) (hm : 2 < m) (hx : x ∈ band n) : 0 < J n m x :=
  div_pos (mul_pos (rad_pos hn hx) (f_pos hn hx)) (by linarith)

lemma f_cont (n : ℝ) (hm : 2 < m) : Continuous (f n m) :=
  (continuous_rpow_const (q := (m-2)/2) (by linarith)).comp
    (show Continuous (rad n) by unfold rad; fun_prop)

lemma q_cont (n : ℝ) (hm : 2 < m) : Continuous (q n m) := by
  have h := intervalIntegral.continuous_primitive (μ := volume)
    (f_cont n hm).intervalIntegrable (√n)
  have he : q n m = fun b => -(∫ x in √n..b, f n m x) := by
    funext b
    rw [q,intervalIntegral.integral_symm]
  rw [he]
  exact h.neg

lemma J_cont (n : ℝ) (hm : 2 < m) : Continuous (J n m) := by
  have := f_cont n hm
  unfold J rad
  fun_prop

lemma q_pos (hn : 0 < n) (hm : 2 < m) (hx : x ∈ band n) : 0 < q n m x := by
  apply intervalIntegral.integral_pos hx.2 (f_cont n hm).continuousOn _
    ⟨x,left_mem_Icc.mpr hx.2.le,f_pos hn hx⟩
  intro z hz
  apply rpow_nonneg
  unfold rad
  nlinarith [sq_sqrt hn.le, mul_nonneg (sub_nonneg.mpr hz.2)
    (sub_nonneg.mpr (hx.1.trans hz.1).le)]

lemma q_deriv (n x : ℝ) (hm : 2 < m) : HasDerivAt (q n m) (-f n m x) x :=
  intervalIntegral.integral_hasDerivAt_left ((f_cont n hm).intervalIntegrable _ _)
    ((f_cont n hm).stronglyMeasurableAtFilter _ _) (f_cont n hm).continuousAt

private lemma rad_deriv (n x : ℝ) : HasDerivAt (rad n) (-2*x) x := by
  exact (((hasDerivAt_id' x).pow 2).const_sub n).congr_deriv (by norm_num)

lemma f_deriv (hn : 0 < n) (hx : x ∈ band n) (m : ℝ) :
    HasDerivAt (f n m) (-(m-2)*x*f n m x/rad n x) x := by
  have hr := rad_pos hn hx
  refine ((rad_deriv n x).rpow_const (p := (m-2)/2) (.inl hr.ne')).congr_deriv ?_
  rw [rpow_sub_one hr.ne']
  unfold f
  ring

lemma J_deriv (hn : 0 < n) (hm : 2 < m) (hx : x ∈ band n) :
    HasDerivAt (J n m) (-x*f n m x) x := by
  have hr := rad_pos hn hx
  have hm' : 0 < m := by linarith
  refine (((rad_deriv n x).mul (f_deriv hn hx m)).div_const m).congr_deriv ?_
  field_simp
  ring

private lemma J_end (hn : 0 < n) (m : ℝ) : J n m (√n) = 0 := by
  simp [J,rad,sq_sqrt hn.le]

private lemma q_end (n m : ℝ) : q n m (√n) = 0 := by simp [q]

lemma J_integral (hn : 0 < n) (hm : 2 < m) (hx : x ∈ band n) :
    (∫ z in x..√n, z*f n m z) = J n m x := by
  have := f_cont n hm
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun z => -J n m z)
    hx.2.le (J_cont n hm).neg.continuousOn (fun z hz =>
      (J_deriv hn hm (inside hx hz)).neg.congr_deriv (by ring))
      ((continuous_id'.fun_mul this).intervalIntegrable _ _), J_end hn]
  ring

lemma A_pos (hn : 0 < n) (hm : 2 < m) (hx : x ∈ band n) : 0 < A n m x := by
  have hc := f_cont n hm
  unfold A q
  rw [← J_integral hn hm hx, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub ((continuous_id'.fun_mul hc).intervalIntegrable _ _)
      ((continuous_const.fun_mul hc).intervalIntegrable _ _)]
  obtain ⟨z,hz,hr⟩ := exists_between hx.2
  refine intervalIntegral.integral_pos hx.2 (by fun_prop) ?_ ⟨z,⟨hz.le,hr.le⟩,?_⟩
  · intro u hu
    rcases hu.2.eq_or_lt with rfl|h
    · have he : f n m (√n) = 0 := by
        rw [f,rad,sq_sqrt hn.le,sub_self,zero_rpow (by linarith : (m-2)/2 ≠ 0)]
      simp [he]
    rw [← sub_mul]
    exact mul_nonneg (sub_nonneg.mpr hu.1.le) (f_pos hn (inside hx ⟨hu.1,h⟩)).le
  rw [← sub_mul]
  exact mul_pos (sub_pos.mpr hz) (f_pos hn (inside hx ⟨hz,hr⟩))

lemma A_deriv (hn : 0 < n) (hm : 2 < m) (hx : x ∈ band n) :
    HasDerivAt (A n m) (-q n m x) x := by
  refine ((J_deriv hn hm hx).sub ((hasDerivAt_id' x).mul (q_deriv n x hm))).congr_deriv ?_
  ring

lemma B_deriv (hn : 0 < n) (hm : 2 < m) (hx : x ∈ band n) :
    HasDerivAt (B n m) (-2*A n m x) x := by
  have dq := q_deriv n x hm
  have dj := J_deriv hn hm hx
  have dx := hasDerivAt_id' x
  refine (((((dq.const_mul n).add ((dx.const_mul m).mul dj)).div_const (m+1)).sub
    ((dx.const_mul 2).mul dj)).add ((dx.pow 2).mul dq)).congr_deriv ?_
  have hm' : 0 < m := by linarith
  unfold A J rad
  simp only [Pi.pow_apply]
  field_simp
  ring

/-- The log slope of the sphere density bounds the hazard. -/
lemma hazard_floor (hn : 0 < n) (hm : 2 < m) (hx : x ∈ band n) :
    (m-2)*x*q n m x ≤ rad n x*f n m x := by
  have h := A_pos hn hm hx
  unfold A J at h
  have hm' : 0 < m := by linarith
  have hJ := J_pos hn hm hx
  unfold J at hJ
  linarith only [mul_pos (show 0 < m-2 by linarith) (sub_pos.mpr
    (show x*q n m x < rad n x*f n m x/m from sub_pos.mp h)), hJ,
    div_mul_cancel₀ (rad n x*f n m x) hm'.ne']

theorem hazard_mono (hn : 0 < n) (hm : 2 < m) (hx : x ∈ band n) (hy : y ∈ band n)
    (h : x ≤ y) : f n m x / q n m x ≤ f n m y / q n m y := by
  apply up (g := fun z => f n m z / q n m z) hx hy h
  intro z hz
  have hz' := mid hx hy hz
  have hr := rad_pos hn hz'
  refine ⟨_,(f_deriv hn hz' m).fun_div (q_deriv n z hm) (q_pos hn hm hz').ne',
    div_nonneg ?_ (sq_nonneg _)⟩
  field_simp
  linarith only [mul_le_mul_of_nonneg_right (hazard_floor hn hm hz') (f_pos (m := m) hn hz').le]

lemma excess_hazard (hn : 0 < n) (hm : 2 < m) (hx : x ∈ band n) :
    f n m x * A n m x ≤ q n m x ^ 2 := by
  have hc := q_cont n hm
  have hj := J_cont n hm
  have h : f n m x * A n m x - q n m x * q n m x ≤
      f n m x * A n m (√n) - q n m x * q n m (√n) := by
    apply rise (g := fun z => f n m x * A n m z - q n m x * q n m z)
      hx.2.le (by unfold A; fun_prop)
    intro z hz
    have hz' := inside hx hz
    refine ⟨_,((A_deriv hn hm hz').const_mul _).sub ((q_deriv n z hm).const_mul _),?_⟩
    linarith only [(div_le_div_iff₀ (q_pos hn hm hx) (q_pos hn hm hz')).mp
      (hazard_mono hn hm hx hz' hz.1.le)]
  simpa [A,J_end hn,q_end,sq,sub_nonpos] using h

lemma excess_mono (hn : 0 < n) (hm : 2 < m) (hx : x ∈ band n) (hy : y ∈ band n)
    (h : x ≤ y) : A n m y / q n m y ≤ A n m x / q n m x := by
  apply neg_le_neg_iff.mp
  apply up (g := fun z => -(A n m z / q n m z)) hx hy h
  intro z hz
  have hz' := mid hx hy hz
  refine ⟨_,((A_deriv hn hm hz').fun_div (q_deriv n z hm) (q_pos hn hm hz').ne').neg,
    neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _))⟩
  linarith only [excess_hazard hn hm hz']

/-- Integrate the decreasing mean residual life once more. No log-concavity
or moment estimate is assumed, including for the tilted coordinate `m = n`. -/
theorem tilted_second (hn : 0 < n) (hm : 2 < m) (hx : x ∈ band n) :
    B n m x * q n m x ≤ 2*A n m x ^ 2 := by
  have hc := q_cont n hm
  have hj := J_cont n hm
  have h : B n m x * q n m x - 2*A n m x*A n m x ≤
      B n m (√n)*q n m x - 2*A n m x*A n m (√n) := by
    apply rise (g := fun z => B n m z*q n m x - 2*A n m x*A n m z)
      hx.2.le (by unfold B A; fun_prop)
    intro z hz
    have hz' := inside hx hz
    refine ⟨_,((B_deriv hn hm hz').mul_const _).sub ((A_deriv hn hm hz').const_mul _),?_⟩
    linarith only [(div_le_div_iff₀ (q_pos hn hm hz') (q_pos hn hm hx)).mp
      (excess_mono hn hm hx hz' hz.1.le)]
  rw [show B n m (√n) = 0 by simp [B,q_end,J_end hn],
    show A n m (√n) = 0 by simp [A,q_end,J_end hn]] at h
  linarith only [h]

def Rp (n m x : ℝ) := m*(x*R n m x-1)/rad n x

lemma R_deriv (hn : 0 < n) (hm : 2 < m) (hx : x ∈ band n) :
    HasDerivAt (R n m) (Rp n m x) x := by
  have hr := rad_pos hn hx
  have hf := f_pos (m := m) hn hx
  have hm' : 0 < m := by linarith
  refine ((q_deriv n x hm).fun_div (J_deriv hn hm hx) (J_pos hn hm hx).ne').congr_deriv ?_
  unfold Rp R J
  field_simp
  ring

lemma Rp_neg (hn : 0 < n) (hm : 2 < m) (hx : x ∈ band n) : Rp n m x < 0 := by
  unfold Rp R
  apply div_neg_of_neg_of_pos _ (rad_pos hn hx)
  apply mul_neg_of_pos_of_neg (by linarith)
  rw [← mul_div_assoc, sub_neg, div_lt_iff₀ (J_pos hn hm hx),one_mul]
  exact sub_pos.mp (A_pos hn hm hx)

lemma Rp_deriv (hn : 0 < n) (hm : 2 < m) (hx : x ∈ band n) :
    HasDerivAt (Rp n m)
      (m*((n+(m+1)*x^2)*R n m x-(m+2)*x)/rad n x^2) x := by
  have hr := rad_pos hn hx
  refine (((((hasDerivAt_id' x).mul (R_deriv hn hm hx)).sub_const 1).const_mul m).fun_div
    (rad_deriv n x) hr.ne').congr_deriv ?_
  simp only [Rp, Pi.mul_apply]
  field_simp
  unfold rad
  ring

/-- A rational barrier for the tilted Mills ratio. Differentiating after
multiplication by `J` leaves a square, avoiding an improper integral. -/
lemma R_lower (hn : 0 < n) (hm : 2 < m) (hx : x ∈ band n) :
    (m+2)*x ≤ (n+(m+1)*x^2)*R n m x := by
  have hp : 0 < m := by linarith
  let g := fun z : ℝ => (m+2)*z/(n+(m+1)*z^2)
  have hc : Continuous g := by unfold g; fun_prop (disch := intros; positivity)
  have h : J n m x*g x - q n m x ≤ J n m (√n)*g (√n) - q n m (√n) := by
    apply rise (g := fun z => J n m z*g z-q n m z) hx.2.le
      (((J_cont n hm).mul hc).sub (q_cont n hm)).continuousOn
    intro z hz
    have hz' := inside hx hz
    have hd : 0 < n+(m+1)*z^2 := by positivity
    have dz := hasDerivAt_id' z
    have dg := (dz.const_mul (m+2)).fun_div (((dz.pow 2).const_mul (m+1)).const_add n) hd.ne'
    refine ⟨2*(m+1)*rad n z^2*f n m z/(m*(n+(m+1)*z^2)^2),
      (((J_deriv hn hm hz').mul dg).sub (q_deriv n z hm)).congr_deriv ?_, by
        have := f_pos (m := m) hn hz'; positivity⟩
    simp only [Pi.pow_apply,J]
    field_simp
    unfold rad
    ring
  rw [J_end hn,q_end,zero_mul,sub_zero,sub_nonpos] at h
  rw [R,← mul_div_assoc,le_div_iff₀ (J_pos hn hm hx)]
  unfold g at h
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at h
  linarith only [h]

theorem Rp_mono (hn : 0 < n) (hm : 2 < m) (hx : x ∈ band n) (hy : y ∈ band n)
    (h : x ≤ y) : Rp n m x ≤ Rp n m y := by
  apply up hx hy h
  intro z hz
  have hz' := mid hx hy hz
  exact ⟨_,Rp_deriv hn hm hz', div_nonneg (mul_nonneg (by linarith)
    (sub_nonneg.mpr (R_lower hn hm hz'))) (sq_nonneg _)⟩

lemma R_upper (hn : 0 < n) (hm : 2 < m) (hx : x ∈ band n) (hxp : 0 < x) :
    x*(3*n+(m-1)*x^2)*R n m x ≤ 2*n+m*x^2 := by
  have hp : 0 < m := by linarith
  have hp' : 0 < m-1 := by linarith
  let g := fun z : ℝ => (2*n+m*z^2)/(z*(3*n+(m-1)*z^2))
  have hc : ContinuousOn g (Icc x (√n)) := by
    unfold g
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro z hz
    have := hxp.trans_le hz.1
    positivity
  have h : q n m x - J n m x*g x ≤ q n m (√n) - J n m (√n)*g (√n) := by
    apply rise (g := fun z => q n m z-J n m z*g z) hx.2.le
      ((q_cont n hm).continuousOn.sub ((J_cont n hm).continuousOn.mul hc))
    intro z hz
    have hz' := inside hx hz
    have hz0 := hxp.trans hz.1
    have hd : 0 < z*(3*n+(m-1)*z^2) := by positivity
    have dz := hasDerivAt_id' z
    have dg := (((dz.pow 2).const_mul m).const_add (2*n)).fun_div
      (dz.mul (((dz.pow 2).const_mul (m-1)).const_add (3*n))) hd.ne'
    refine ⟨6*n*rad n z^2*f n m z/(m*(z*(3*n+(m-1)*z^2))^2),
      ((q_deriv n z hm).sub ((J_deriv hn hm hz').mul dg)).congr_deriv ?_, by
        have := f_pos (m := m) hn hz'; positivity⟩
    simp only [Pi.pow_apply,J,Pi.mul_apply]
    field_simp
    unfold rad
    ring
  rw [J_end hn,q_end,zero_mul,sub_zero,sub_nonpos] at h
  rw [R,← mul_div_assoc,div_le_iff₀ (J_pos hn hm hx)]
  unfold g at h
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at h
  linarith only [h]

theorem scaled_Rp (hn : 0 < n) (hm : 2 < m) (hx : x ∈ band n) (hy : y ∈ band n)
    (hxp : 0 < x) (h : x ≤ y) : y^2*Rp n m y ≤ x^2*Rp n m x := by
  apply neg_le_neg_iff.mp
  apply up (g := fun z => -(z^2*Rp n m z)) hx hy h
  intro z hz
  have hz' := mid hx hy hz
  have hz0 := hxp.trans_le hz.1
  have hr := rad_pos hn hz'
  refine ⟨_,(((hasDerivAt_id' z).pow 2).mul (Rp_deriv hn hm hz')).neg,?_⟩
  norm_num [Pi.pow_apply,Rp]
  field_simp
  unfold rad
  linarith only [R_upper hn hm hz' hz0]

def H (n x : ℝ) := J n (n-1) x / q n (n-1) x
def I (n x : ℝ) := J n (n-1) x * (1-(n-1)/n*x*R n n x)
def L (n x : ℝ) := I n x / q n (n-1) x
def gap (n x : ℝ) := q n (n-1) x*R n n x-I n x
def slope (n x : ℝ) := gap n x / A n (n-1) x

variable (hn : 3 < n)
include hn

lemma I_deriv (hx : x ∈ band n) :
    HasDerivAt (I n) (-f n (n-1) x * R n n x) x := by
  have hn' : 0 < n := by linarith
  have hr := rad_pos hn' hx
  have hp : 0 < n-1 := by linarith
  refine ((J_deriv hn' (by linarith : 2 < n-1) hx).fun_mul
    ((((hasDerivAt_id' x).const_mul ((n-1)/n)).fun_mul
      (R_deriv hn' (by linarith) hx)).const_sub 1)).congr_deriv ?_
  unfold J Rp
  field_simp
  unfold rad
  ring

lemma I_pos (hx : x ∈ band n) : 0 < I n x := by
  have hp : 0 < n := by linarith
  have hm : 2 < n := by linarith
  have ha := sub_pos.mp (A_pos hp hm hx)
  apply mul_pos (J_pos hp (by linarith) hx)
  unfold R
  rw [sub_pos,← mul_div_assoc,div_lt_iff₀ (J_pos hp hm hx),one_mul]
  field_simp
  linarith only [mul_lt_mul_of_pos_left ha (show 0 < n-1 by linarith), J_pos hp hm hx]

lemma gap_deriv (hx : x ∈ band n) :
    HasDerivAt (gap n) (q n (n-1) x * Rp n n x) x := by
  refine (((q_deriv n x (by linarith : 2 < n-1)).fun_mul
    (R_deriv (by linarith) (by linarith) hx)).sub (I_deriv hn hx)).congr_deriv ?_
  ring

open scoped Topology

private lemma gap_limit (hx : x ∈ band n) :
    Tendsto (gap n) (𝓝[<] (√n)) (𝓝 0) ∧
    Tendsto (fun z => gap n z + A n (n-1) z*Rp n n z) (𝓝[<] (√n)) (𝓝 0) := by
  have hp : 0 < n := by linarith
  have hm : 2 < n := by linarith
  have hm' : 2 < n-1 := by linarith
  have hmem : ∀ᶠ z in 𝓝[<] (√n), z ∈ Ioo x (√n) := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT hx.2]
    exact self_mem_nhdsWithin
  have hr : IsBoundedUnder (· ≤ ·) (𝓝[<] (√n)) ((fun a => ‖a‖) ∘ R n n) := by
    apply isBoundedUnder_of_eventually_le (a := R n n x)
    filter_upwards [hmem] with z hz
    have hz' := inside hx hz
    rw [Function.comp_apply,Real.norm_eq_abs,abs_of_pos
      (show 0 < R n n z from div_pos (q_pos hp hm hz') (J_pos hp hm hz'))]
    apply neg_le_neg_iff.mp
    apply up (g := fun u => -R n n u) hx hz' hz.1.le
    intro u hu
    exact ⟨_,(R_deriv hp hm (mid hx hz' hu)).neg,neg_nonneg.mpr
      (Rp_neg hp hm (mid hx hz' hu)).le⟩
  have hd : IsBoundedUnder (· ≤ ·) (𝓝[<] (√n)) ((fun a => ‖a‖) ∘ Rp n n) := by
    apply isBoundedUnder_of_eventually_le (a := -Rp n n x)
    filter_upwards [hmem] with z hz
    have hz' := inside hx hz
    rw [Function.comp_apply,Real.norm_eq_abs,abs_of_neg (Rp_neg hp hm hz')]
    exact neg_le_neg (Rp_mono hp hm hx hz' hz.1.le)
  have hq : Tendsto (q n (n-1)) (𝓝[<] (√n)) (𝓝 0) := by
    rw [← q_end n (n-1)]
    exact (q_cont n hm').continuousWithinAt
  have hj : Tendsto (J n (n-1)) (𝓝[<] (√n)) (𝓝 0) := by
    rw [← J_end hp (n-1)]
    exact (J_cont n hm').continuousWithinAt
  have hz : Tendsto (fun z : ℝ => z) (𝓝[<] (√n)) (𝓝 (√n)) := nhdsWithin_le_nhds
  have ha : Tendsto (A n (n-1)) (𝓝[<] (√n)) (𝓝 0) := by
    unfold A
    simpa only [mul_zero,sub_zero] using hj.sub (hz.mul hq)
  have hi : Tendsto (I n) (𝓝[<] (√n)) (𝓝 0) := by
    have hjr := hj.zero_mul_isBoundedUnder_le hr
    have he : I n = fun z => J n (n-1) z - ((n-1)/n*z)*(J n (n-1) z*R n n z) := by
      funext z; unfold I; ring
    rw [he]
    simpa only [mul_zero,sub_zero] using hj.sub ((hz.const_mul ((n-1)/n)).mul hjr)
  have hg : Tendsto (gap n) (𝓝[<] (√n)) (𝓝 0) := by
    unfold gap
    simpa only [sub_zero] using (hq.zero_mul_isBoundedUnder_le hr).sub hi
  exact ⟨hg, by simpa only [add_zero] using hg.add (ha.zero_mul_isBoundedUnder_le hd)⟩

theorem gap_bounds (hx : x ∈ band n) :
    0 ≤ gap n x ∧ gap n x + A n (n-1) x * Rp n n x ≤ 0 := by
  have hp : 0 < n := by linarith
  have hm : 2 < n := by linarith
  have hm' : 2 < n-1 := by linarith
  have hmem : ∀ᶠ z in 𝓝[<] (√n), z ∈ Ioo x (√n) := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT hx.2]
    exact self_mem_nhdsWithin
  obtain ⟨hg,hd⟩ := gap_limit hn hx
  constructor
  · apply le_of_tendsto hg
    filter_upwards [hmem] with z hz
    apply neg_le_neg_iff.mp
    apply up (g := fun u => -gap n u) hx (inside hx hz) hz.1.le
    intro u hu
    have hu' := mid hx (inside hx hz) hu
    exact ⟨_,(gap_deriv hn hu').neg,neg_nonneg.mpr
      (mul_nonpos_of_nonneg_of_nonpos (q_pos hp hm' hu').le (Rp_neg hp hm hu').le)⟩
  apply ge_of_tendsto hd
  filter_upwards [hmem] with z hz
  apply up (g := fun u => gap n u + A n (n-1) u * Rp n n u) hx (inside hx hz) hz.1.le
  intro u hu
  have hu' := mid hx (inside hx hz) hu
  refine ⟨_,(gap_deriv hn hu').add ((A_deriv hp hm' hu').fun_mul (Rp_deriv hp hm hu')),?_⟩
  have he := div_nonneg (mul_nonneg hp.le (sub_nonneg.mpr (R_lower hp hm hu')))
    (sq_nonneg (rad n u))
  linarith only [mul_nonneg (A_pos hp hm' hu').le he]

lemma slope_nonneg (hx : x ∈ band n) : 0 ≤ slope n x :=
  div_nonneg (gap_bounds hn hx).1 (A_pos (by linarith) (by linarith) hx).le

lemma slope_anti (hx : x ∈ band n) (hy : y ∈ band n) (h : x ≤ y) :
    slope n y ≤ slope n x := by
  apply neg_le_neg_iff.mp
  apply up (g := fun z => -slope n z) hx hy h
  intro z hz
  have hz' := mid hx hy hz
  have hp : 0 < n := by linarith
  have hm : 2 < n-1 := by linarith
  refine ⟨_,((gap_deriv hn hz').fun_div (A_deriv hp hm hz') (A_pos hp hm hz').ne').neg,
    neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _))⟩
  linarith only [mul_nonpos_of_nonneg_of_nonpos (q_pos hp hm hz').le (gap_bounds hn hz').2]

def speed (n x : ℝ) := f n (n-1) x * A n (n-1) x / q n (n-1) x^2

lemma speed_pos (hx : x ∈ band n) : 0 < speed n x := by
  have hp : 0 < n := by linarith
  have hm : 2 < n-1 := by linarith
  exact div_pos (mul_pos (f_pos hp hx) (A_pos hp hm hx)) (sq_pos_of_pos (q_pos hp hm hx))

lemma H_deriv (hx : x ∈ band n) : HasDerivAt (H n) (speed n x) x := by
  have hp : 0 < n := by linarith
  have hm : 2 < n-1 := by linarith
  refine ((J_deriv hp hm hx).fun_div (q_deriv n x hm) (q_pos hp hm hx).ne').congr_deriv ?_
  unfold speed A
  ring

lemma L_deriv (hx : x ∈ band n) : HasDerivAt (L n) (-slope n x * speed n x) x := by
  have hp : 0 < n := by linarith
  have hm : 2 < n-1 := by linarith
  have ha := A_pos hp hm hx
  refine ((I_deriv hn hx).fun_div (q_deriv n x hm) (q_pos hp hm hx).ne').congr_deriv ?_
  unfold slope gap speed
  field_simp
  ring

theorem order (hx : x ∈ band n) (hy : y ∈ band n) (h : x ≤ y) :
    q n (n-1) y ≤ q n (n-1) x ∧ H n x ≤ H n y ∧ L n y ≤ L n x := by
  refine ⟨neg_le_neg_iff.mp ?_,up hx hy h (fun z hz =>
    ⟨_,H_deriv hn (mid hx hy hz),(speed_pos hn (mid hx hy hz)).le⟩),neg_le_neg_iff.mp ?_⟩
  · apply up (g := fun z => -q n (n-1) z) hx hy h
    intro z hz
    exact ⟨_,(q_deriv n z (by linarith : 2 < n-1)).neg,by
      rw [neg_neg]; exact (f_pos (by linarith) (mid hx hy hz)).le⟩
  apply up (g := fun z => -L n z) hx hy h
  intro z hz
  have hz' := mid hx hy hz
  exact ⟨_,(L_deriv hn hz').neg,neg_nonneg.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (slope_nonneg hn hz')) (speed_pos hn hz').le)⟩

theorem tangentL (ht : t ∈ band n) (hx : x ∈ band n) :
    0 ≤ L n x - L n t + slope n t*(H n x-H n t) := by
  let g := fun z => L n z + slope n t * H n z
  have hd (z : ℝ) (hz : z ∈ band n) : HasDerivAt g ((slope n t-slope n z)*speed n z) z :=
    ((L_deriv hn hz).add ((H_deriv hn hz).const_mul _)).congr_deriv (by ring)
  suffices g t ≤ g x by unfold g at this; linarith only [this]
  rcases le_total t x with h|h
  · exact up ht hx h fun z hz =>
      ⟨_,hd z (mid ht hx hz),mul_nonneg (sub_nonneg.mpr
        (slope_anti hn ht (mid ht hx hz) hz.1)) (speed_pos hn (mid ht hx hz)).le⟩
  apply neg_le_neg_iff.mp
  exact up (g := fun z => -g z) hx ht h fun z hz =>
    ⟨_,(hd z (mid hx ht hz)).neg,neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (slope_anti hn (mid hx ht hz) ht hz.2)) (speed_pos hn (mid hx ht hz)).le)⟩

def priceSlope (n t : ℝ) := q n (n-1) t / A n (n-1) t
def C (n t : ℝ) := priceSlope n t / (L n t + H n t * slope n t)
def e (n t x : ℝ) := q n (n-1) t / q n (n-1) x - 1
def b (n t x : ℝ) := e n t x + C n t*(H n t*L n x-L n t*H n x)

lemma H_pos (hx : x ∈ band n) : 0 < H n x := by
  have hp : 0 < n := by linarith
  have hm : 2 < n-1 := by linarith
  exact div_pos (J_pos hp hm hx) (q_pos hp hm hx)

lemma L_pos (hx : x ∈ band n) : 0 < L n x :=
  div_pos (I_pos hn hx) (q_pos (by linarith) (by linarith) hx)

lemma priceSlope_pos (ht : t ∈ band n) : 0 < priceSlope n t := by
  have hp : 0 < n := by linarith
  have hm : 2 < n-1 := by linarith
  exact div_pos (q_pos hp hm ht) (A_pos hp hm ht)

lemma C_pos (ht : t ∈ band n) : 0 < C n t :=
  div_pos (priceSlope_pos hn ht)
    (add_pos_of_pos_of_nonneg (L_pos hn ht) (mul_nonneg (H_pos hn ht).le (slope_nonneg hn ht)))

lemma C_eq (ht : t ∈ band n) :
    C n t*(L n t + H n t * slope n t) = priceSlope n t :=
  div_mul_cancel₀ _ (add_pos_of_pos_of_nonneg (L_pos hn ht)
    (mul_nonneg (H_pos hn ht).le (slope_nonneg hn ht))).ne'

lemma priceSlope_eq (ht : t ∈ band n) : priceSlope n t*(H n t-t) = 1 := by
  have hp : 0 < n := by linarith
  have hm : 2 < n-1 := by linarith
  have ha := A_pos hp hm ht
  have hq := q_pos hp hm ht
  unfold priceSlope H
  field_simp
  unfold A
  ring

private def W (n t x : ℝ) := q n (n-1) t - q n (n-1) x -
  priceSlope n t * (J n (n-1) x - H n t * q n (n-1) x)

private lemma W_deriv (ht : t ∈ band n) (hx : x ∈ band n) :
    HasDerivAt (W n t) (priceSlope n t*(x-t)*f n (n-1) x) x := by
  have hm : 2 < n-1 := by linarith
  have dq := q_deriv n x hm
  refine ((dq.const_sub (q n (n-1) t)).sub (((J_deriv (by linarith) hm hx).sub
    (dq.const_mul (H n t))).const_mul (priceSlope n t))).congr_deriv ?_
  linarith only [congrArg (fun a => a*f n (n-1) x) (priceSlope_eq hn ht)]

private lemma W_eq (hx : x ∈ band n) :
    W n t x = q n (n-1) x*(e n t x - priceSlope n t*(H n x-H n t)) := by
  have hq := q_pos (by linarith) (by linarith : 2 < n-1) hx
  unfold W e H
  field_simp

private lemma W_zero (ht : t ∈ band n) : W n t t = 0 := by
  have hq := q_pos (by linarith) (by linarith : 2 < n-1) ht
  rw [W_eq hn ht]
  simp [e,hq.ne']

theorem tangentE (ht : t ∈ band n) (hx : x ∈ band n) :
    C n t*(L n t+H n t*slope n t)*(H n x-H n t) ≤ e n t x := by
  rw [C_eq hn ht,← sub_nonneg]
  apply nonneg_of_mul_nonneg_right _ (q_pos (by linarith) (by linarith : 2 < n-1) hx)
  rw [← W_eq hn hx,← W_zero hn ht]
  have hp := priceSlope_pos hn ht
  rcases le_total t x with h|h
  · exact up ht hx h fun z hz => ⟨_,W_deriv hn ht (mid ht hx hz),
      mul_nonneg (mul_nonneg hp.le (sub_nonneg.mpr hz.1))
        (f_pos (by linarith) (mid ht hx hz)).le⟩
  apply neg_le_neg_iff.mp
  exact up (g := fun z => -W n t z) hx ht h fun z hz =>
    ⟨_,(W_deriv hn ht (mid hx ht hz)).neg,neg_nonneg.mpr
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hp.le
        (sub_nonpos.mpr hz.2)) (f_pos (by linarith) (mid hx ht hz)).le)⟩

private def U (n t M z : ℝ) := M*priceSlope n t*(z-t)+q n (n-1) z

private lemma U_mono (hx : x ∈ band n) (hy : y ∈ band n) (h : x ≤ y) {M : ℝ}
    (hf : ∀ z ∈ Icc x y, f n (n-1) z ≤ M*priceSlope n t) : U n t M x ≤ U n t M y := by
  apply up hx hy h
  intro z hz
  refine ⟨_,(((hasDerivAt_id' z).sub_const t).const_mul (M*priceSlope n t)).add
    (q_deriv n z (by linarith : 2 < n-1)),?_⟩
  linarith only [hf z hz]

private def V (n t M z : ℝ) := 2*M*W n t z - (q n (n-1) t-q n (n-1) z)^2

private lemma V_deriv (ht : t ∈ band n) (hx : x ∈ band n) (M : ℝ) :
    HasDerivAt (V n t M) (2*f n (n-1) x*(U n t M x-U n t M t)) x := by
  refine (((W_deriv hn ht hx).const_mul (2*M)).sub
    (((q_deriv n x (by linarith : 2 < n-1)).const_sub (q n (n-1) t)).pow 2)).congr_deriv ?_
  unfold U
  norm_num
  ring

/-- The price remainder alone pays the full discrepancy loss. On the left use
increasing hazard, on the right decreasing density. -/
private theorem W_loss (ht : t ∈ band n) (ht0 : 0 ≤ t) (hx : x ∈ band n) :
    (q n (n-1) t-q n (n-1) x)^2 ≤ 2*max (q n (n-1) t) (q n (n-1) x)*W n t x := by
  have hp : 0 < n := by linarith
  have hm : 2 < n-1 := by linarith
  have hq := q_pos hp hm ht
  have hf : f n (n-1) t ≤ q n (n-1) t*priceSlope n t := by
    rw [priceSlope,← mul_div_assoc,le_div_iff₀ (A_pos hp hm ht),← sq]
    exact excess_hazard hp hm ht
  let M := max (q n (n-1) t) (q n (n-1) x)
  suffices V n t M t ≤ V n t M x by
    simpa [V,W_zero hn ht,sub_nonneg,M] using this
  rcases le_total t x with h|h
  · have hb (z) (hz : z ∈ Icc t x) : f n (n-1) z ≤ M*priceSlope n t := by
      apply le_trans _ (hf.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (priceSlope_pos hn ht).le))
      apply rpow_le_rpow (rad_pos hp (mid ht hx hz)).le _ (by linarith)
      exact sub_le_sub_left (pow_le_pow_left₀ ht0 hz.1 2) _
    apply up (g := V n t M) ht hx h
    intro z hz
    have hz' := mid ht hx hz
    exact ⟨_,V_deriv hn ht hz' M,mul_nonneg (mul_nonneg (by norm_num) (f_pos hp hz').le)
      (sub_nonneg.mpr (U_mono hn ht hz' hz.1 fun u hu => hb u ⟨hu.1,hu.2.trans hz.2⟩))⟩
  have hb (z) (hz : z ∈ Icc x t) : f n (n-1) z ≤ M*priceSlope n t := by
    have hz' := mid hx ht hz
    have h1 := (hazard_mono hp hm hz' ht hz.2).trans ((div_le_iff₀' hq).mpr hf)
    exact ((div_le_iff₀' (q_pos hp hm hz')).mp h1).trans (mul_le_mul_of_nonneg_right
      (((order hn hx hz' hz.1).1).trans (le_max_right _ _)) (priceSlope_pos hn ht).le)
  apply neg_le_neg_iff.mp
  apply up (g := fun z => -V n t M z) hx ht h
  intro z hz
  have hz' := mid hx ht hz
  exact ⟨_,(V_deriv hn ht hz' M).neg,neg_nonneg.mpr
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (f_pos hp hz').le)
      (sub_nonpos.mpr (U_mono hn hz' ht hz.2 fun u hu => hb u ⟨hz.1.trans hu.1,hu.2⟩)))⟩

theorem loss (ht : t ∈ band n) (ht0 : 0 ≤ t) (hx : x ∈ band n) :
    e n t x ^ 2 ≤ 2*(1+max (e n t x) 0)*b n t x := by
  have hq := q_pos (by linarith) (by linarith : 2 < n-1) hx
  have he : q n (n-1) x * e n t x = q n (n-1) t - q n (n-1) x := by
    rw [e,mul_sub,mul_div_cancel₀ _ hq.ne',mul_one]
  have hM : max (q n (n-1) t) (q n (n-1) x) =
      q n (n-1) x*(1+max (e n t x) 0) := by
    rw [mul_add,mul_one,mul_max_of_nonneg _ _ hq.le,he,mul_zero,add_max,add_zero,
      add_sub_cancel]
  have hw := W_loss hn ht ht0 hx
  rw [← he,hM,W_eq hn hx] at hw
  apply le_trans (b := 2*(1+max (e n t x) 0)*(e n t x-priceSlope n t*(H n x-H n t)))
  · apply le_of_mul_le_mul_left _ (sq_pos_of_pos hq)
    linarith only [hw]
  apply mul_le_mul_of_nonneg_left _ (by have := le_max_right (e n t x) 0; positivity)
  rw [b,← C_eq hn ht]
  linarith only [mul_nonneg (mul_pos (C_pos hn ht) (H_pos hn ht)).le (tangentL hn ht hx)]

omit hn in
private lemma rad_nonneg (hp : 0 < n) (hx : x ∈ band n) {z} (hz : z ∈ Icc x (√n)) :
    0 ≤ rad n z := by
  unfold rad
  nlinarith [sq_sqrt hp.le, mul_nonneg (sub_nonneg.mpr hz.2)
    (sub_nonneg.mpr (hx.1.trans_le hz.1).le)]

lemma tilt (hr : 0 ≤ rad n x) : f n n x = √(rad n x)*f n (n-1) x := by
  rcases hr.eq_or_lt with hr|hr
  · rw [f,← hr,zero_rpow (by linarith : (n-2)/2 ≠ 0),sqrt_zero,zero_mul]
  rw [f,f,sqrt_eq_rpow,← rpow_add hr]
  congr 1
  ring

lemma I_eq (hx : x ∈ band n) :
    I n x = J n (n-1) x - (x/√(rad n x))*q n n x := by
  have hp : 0 < n := by linarith
  have hm : 0 < n-1 := by linarith
  have hr := rad_pos hp hx
  have hf := f_pos (m := n-1) hp hx
  have hs := sqrt_pos_of_pos hr
  unfold I R J
  rw [tilt hn hr.le]
  field_simp

/-- The original tail integral defining the mean coefficient, including
negative cutoffs. -/
theorem I_integral (hx : x ∈ band n) :
    (∫ z in x..√n, (z-x*√((n-z^2)/(n-x^2)))*f n (n-1) z) = I n x := by
  have hp : 0 < n := by linarith
  have hm : 2 < n-1 := by linarith
  rw [I_eq hn hx,← J_integral hp hm hx,q,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub ((continuous_id'.fun_mul (f_cont n hm)).intervalIntegrable _ _)
      ((continuous_const.fun_mul (f_cont n (by linarith : 2 < n))).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hx.2.le]
  intro z hz
  have hr := rad_nonneg hp hx hz
  dsimp only
  rw [tilt hn hr,sqrt_div (show 0 ≤ n-z^2 from hr)]
  unfold rad
  ring

omit hn in
lemma second_integral (hp : 0 < n) (hm : 2 < m) (hx : x ∈ band n) :
    (∫ z in x..√n, z^2*f n m z) = (n*q n m x + m*x*J n m x)/(m+1) := by
  have hj := J_cont n hm
  have hq := q_cont n hm
  let g := fun z => -((n*q n m z + m*z*J n m z)/(m+1))
  have hd (z : ℝ) (hz : z ∈ Ioo x (√n)) : HasDerivAt g (z^2*f n m z) z := by
    have hm' : 0 < m := by linarith
    refine ((((q_deriv n z hm).const_mul n).add (((hasDerivAt_id' z).const_mul m).fun_mul
      (J_deriv hp hm (inside hx hz)))).div_const (m+1)).neg.congr_deriv ?_
    unfold J rad
    field_simp
    ring
  have hc : Continuous (fun z => z^2*f n m z) := by have := f_cont n hm; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := g) hx.2.le
    (by unfold g; fun_prop) hd (hc.intervalIntegrable _ _)]
  simp [g,J_end hp,q_end]

omit hn in
lemma variance (hp : 0 < n) (hm : 2 < m) (hx : x ∈ band n) (a : ℝ) :
    0 ≤ (n*q n m x + m*x*J n m x)/(m+1) - 2*a*J n m x + a^2*q n m x := by
  have hc := f_cont n hm
  have h2 : Continuous (fun z => z^2*f n m z) := by fun_prop
  have h1 : Continuous (fun z => 2*a*(z*f n m z)) := by fun_prop
  rw [← second_integral hp hm hx,← J_integral hp hm hx,q,
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul (a^2),
    ← intervalIntegral.integral_sub (h2.intervalIntegrable _ _) (h1.intervalIntegrable _ _),
    ← intervalIntegral.integral_add ((h2.fun_sub h1).intervalIntegrable _ _)
      ((continuous_const.fun_mul hc).intervalIntegrable _ _)]
  apply intervalIntegral.integral_nonneg hx.2.le
  intro z hz
  have hf : 0 ≤ f n m z := rpow_nonneg (rad_nonneg hp hx hz) _
  linarith only [mul_nonneg (sq_nonneg (z-a)) hf]

/-- The extra square-root tilt decreases the tail mean. -/
theorem tilted_order (hx : x ∈ band n) : 1 ≤ H n x*R n n x := by
  have hp : 0 < n := by linarith
  have hm : 2 < n-1 := by linarith
  have hm' : 2 < n := by linarith
  let g := fun z => J n n z*R n (n-1) z-q n n z
  have hmem : ∀ᶠ z in 𝓝[<] (√n), z ∈ Ioo x (√n) := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT hx.2]
    exact self_mem_nhdsWithin
  have hr : IsBoundedUnder (· ≤ ·) (𝓝[<] (√n)) ((fun a => ‖a‖) ∘ R n (n-1)) := by
    apply isBoundedUnder_of_eventually_le (a := R n (n-1) x)
    filter_upwards [hmem] with z hz
    have hz' := inside hx hz
    rw [Function.comp_apply,Real.norm_eq_abs,abs_of_pos
      (show 0 < R n (n-1) z from div_pos (q_pos hp hm hz') (J_pos hp hm hz'))]
    apply neg_le_neg_iff.mp
    apply up (g := fun u => -R n (n-1) u) hx hz' hz.1.le
    intro u hu
    exact ⟨_,(R_deriv hp hm (mid hx hz' hu)).neg,neg_nonneg.mpr
      (Rp_neg hp hm (mid hx hz' hu)).le⟩
  have hq : Tendsto (q n n) (𝓝[<] (√n)) (𝓝 0) := by
    rw [← q_end n n]
    exact (q_cont n hm').continuousWithinAt
  have hj : Tendsto (J n n) (𝓝[<] (√n)) (𝓝 0) := by
    rw [← J_end hp n]
    exact (J_cont n hm').continuousWithinAt
  have hg : Tendsto g (𝓝[<] (√n)) (𝓝 0) := by
    unfold g
    simpa only [sub_zero] using (hj.zero_mul_isBoundedUnder_le hr).sub hq
  have h : g x ≤ 0 := by
    apply ge_of_tendsto hg
    filter_upwards [hmem] with z hz
    apply up (g := g) hx (inside hx hz) hz.1.le
    intro u hu
    have hu' := mid hx (inside hx hz) hu
    have hr' := rad_pos hp hu'
    have h1 : 0 < 1-u*R n (n-1) u := by
      rw [sub_pos,R,← mul_div_assoc,div_lt_iff₀ (J_pos hp hm hu'),one_mul]
      exact sub_pos.mp (A_pos hp hm hu')
    refine ⟨f n n u*(1-u*R n (n-1) u)/n,(((J_deriv hp hm' hu').fun_mul
      (R_deriv hp hm hu')).sub (q_deriv n u hm')).congr_deriv ?_,
      (div_pos (mul_pos (f_pos hp hu') h1) hp).le⟩
    unfold Rp J
    field_simp
    ring
  unfold g R at h
  rw [sub_nonpos,← mul_div_assoc,div_le_iff₀ (J_pos hp hm hx)] at h
  rw [H,R,div_mul_div_comm,le_div_iff₀ (mul_pos (q_pos hp hm hx) (J_pos hp hm' hx))]
  linarith only [h]

private lemma tilt_mass (hx : x ∈ band n) : q n n x ≤ √n*q n (n-1) x := by
  have hp : 0 < n := by linarith
  have hm : 2 < n-1 := by linarith
  unfold q
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hx.2.le
    ((f_cont n (by linarith : 2 < n)).intervalIntegrable _ _)
    ((continuous_const.fun_mul (f_cont n hm)).intervalIntegrable _ _)
  intro z hz
  have hr := rad_nonneg hp hx hz
  rw [tilt hn hr]
  exact mul_le_mul_of_nonneg_right (sqrt_le_sqrt (sub_le_self _ (sq_nonneg _)))
    (rpow_nonneg hr _)

/-- Pointwise moment bound for a fixed transverse cutoff. Mixing cutoffs
requires a separate statement about the chamber law. -/
theorem product (hx : x ∈ band n) : H n x*L n x ≤ n/(n-1) := by
  have hp : 0 < n := by linarith
  have hm : 2 < n-1 := by linarith
  have hm' : 0 < n-1 := by linarith
  have hq := q_pos hp hm hx
  have hh := H_pos hn hx
  have hj : J n (n-1) x = H n x*q n (n-1) x := (div_mul_cancel₀ _ hq.ne').symm
  rcases le_total 0 x with h|h
  · have hv := variance hp hm hx (H n x)
    rw [hj,sub_add_cancel] at hv
    have h2 : H n x^2 - ((n-1)/n)*x*H n x ≤ 1 := by
      field_simp at hv ⊢
      apply le_of_mul_le_mul_left _ hq
      linarith only [hv]
    have hl : L n x = H n x*(1-(n-1)/n*x*R n n x) := by
      rw [L,I,hj]; field_simp
    rw [hl]
    apply le_trans _ ((one_le_div hm').mpr (by linarith))
    linarith only [h2,mul_le_mul_of_nonneg_left (tilted_order hn hx)
      (show 0 ≤ (n-1)/n*x*H n x by positivity)]
  have hr := rad_pos hp hx
  have hs := sqrt_pos_of_pos hr
  have hn' := sqrt_pos_of_pos hp
  have hl : L n x ≤ (√n/√(rad n x))*(H n x-x) := by
    have hb := mul_le_mul_of_nonneg_left (tilt_mass hn hx) (neg_nonneg.mpr h)
    have hle := sqrt_le_sqrt (show rad n x ≤ n from sub_le_self _ (sq_nonneg _))
    rw [L,I_eq hn hx,hj]
    field_simp
    linarith only [hb,mul_le_mul_of_nonneg_right hle (mul_pos hh hq).le]
  have he : H n x*(H n x-x) ≤ rad n x/(n-1) := by
    have hv := excess_hazard hp hm hx
    unfold A at hv
    rw [hj] at hv
    have hf : f n (n-1) x * rad n x = (n-1)*(H n x*q n (n-1) x) := by
      rw [← hj,J,mul_div_cancel₀ _ hm'.ne',mul_comm]
    field_simp
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hq)
    linarith only [mul_le_mul_of_nonneg_left hv hr.le,
      congrArg (fun v => v*(H n x*q n (n-1) x-x*q n (n-1) x)) hf]
  apply (mul_le_mul_of_nonneg_left hl hh.le).trans
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left he (div_pos hn' hs).le).trans
  rw [← mul_div_assoc,div_le_div_iff_of_pos_right hm']
  have hle := sqrt_le_sqrt (show rad n x ≤ n from sub_le_self _ (sq_nonneg _))
  rw [div_mul_eq_mul_div,div_le_iff₀ hs]
  nlinarith only [mul_le_mul_of_nonneg_left hle (mul_pos hn' hs).le,
    congrArg (fun v => √n*v) (sq_sqrt hr.le),congrArg (fun v => v*√(rad n x)) (sq_sqrt hp.le)]

lemma hazard_lower (ht : t ∈ band n) :
    (n-1)*t/rad n t ≤ f n (n-1) t/q n (n-1) t := by
  have hp : 0 < n := by linarith
  have hm : 2 < n-1 := by linarith
  have h := sub_pos.mp (A_pos hp hm ht)
  rw [J,lt_div_iff₀ (by linarith)] at h
  rw [div_le_div_iff₀ (rad_pos hp ht) (q_pos hp hm ht)]
  linarith only [h]

lemma hazard_upper (ht : t ∈ band n) :
    f n (n-1) t / q n (n-1) t ≤ priceSlope n t := by
  have hp : 0 < n := by linarith
  have hm : 2 < n-1 := by linarith
  rw [priceSlope,div_le_div_iff₀ (q_pos hp hm ht) (A_pos hp hm ht),← sq]
  exact excess_hazard hp hm ht

lemma right_loss (ht : t ∈ band n) (ht0 : 0 ≤ t) (hx : x ∈ band n) (htx : t ≤ x) :
    ((n-1)*t/rad n t)^2*(x-t)^2/2 ≤ b n t x := by
  have hp : 0 < n := by linarith
  have hm : 2 < n-1 := by linarith
  have hq := q_pos hp hm hx
  have hP := priceSlope_pos hn ht
  have hw : priceSlope n t*f n (n-1) x*(x-t)^2/2 ≤ W n t x := by
    let g := fun z => W n t z-priceSlope n t*f n (n-1) x*(z-t)^2/2
    suffices g t ≤ g x by simpa [g,W_zero hn ht,sub_nonneg] using this
    apply up (g := g) ht hx htx
    intro z hz
    have hz' := mid ht hx hz
    have hf : f n (n-1) x ≤ f n (n-1) z := by
      apply rpow_le_rpow (rad_pos hp hx).le _ (by linarith)
      exact sub_le_sub_left (pow_le_pow_left₀ (ht0.trans hz.1) hz.2 2) _
    refine ⟨_,(W_deriv hn ht hz').sub (((((hasDerivAt_id' z).sub_const t).pow 2).const_mul
      (priceSlope n t*f n (n-1) x)).div_const 2),?_⟩
    norm_num
    linarith only [mul_le_mul_of_nonneg_left hf (mul_nonneg hP.le (sub_nonneg.mpr hz.1))]
  have hl := hazard_lower hn ht
  have hl0 : 0 ≤ (n-1)*t/rad n t :=
    div_nonneg (mul_nonneg (by linarith) ht0) (rad_pos hp ht).le
  have hb : ((n-1)*t/rad n t)^2 ≤ priceSlope n t * (f n (n-1) x/q n (n-1) x) := by
    rw [sq]
    exact mul_le_mul (hl.trans (hazard_upper hn ht))
      (hl.trans (hazard_mono hp hm ht hx htx)) hl0 hP.le
  rw [← mul_div_assoc,le_div_iff₀ hq] at hb
  rw [W_eq hn hx] at hw
  apply le_trans (b := e n t x-priceSlope n t*(H n x-H n t))
  · apply le_of_mul_le_mul_left _ hq
    linarith only [hw,mul_le_mul_of_nonneg_right hb (sq_nonneg (x-t))]
  rw [b,← C_eq hn ht]
  linarith only [mul_nonneg (mul_pos (C_pos hn ht) (H_pos hn ht)).le (tangentL hn ht hx)]

lemma H_strict : StrictMonoOn (H n) (band n) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · exact fun z hz => (H_deriv hn hz).continuousAt.continuousWithinAt
  intro z hz
  have hz' := interior_subset hz
  rw [(H_deriv hn hz').deriv]
  exact speed_pos hn hz'

omit hn in
lemma L_formula (x : ℝ) :
    L n x = H n x * (1-(n-1)/n*x*R n n x) := by
  unfold H L I
  ring

theorem threshold {K : ℝ} (hk : 1 < K) (hkn : K < n) :
    ∃! t, t ∈ band n ∧ 0 < t ∧ H n t = K*L n t := by
  have hp : 0 < n := by linarith
  have hk0 : 0 < K := by linarith
  have hm : 2 < n := by linarith
  have hr := sqrt_pos_of_pos hp
  have h0 : (0:ℝ) ∈ band n := ⟨neg_lt_zero.mpr hr,hr⟩
  let a := n*(K-1)/(K*(n-1))
  have ha : 0 < a := div_pos (mul_pos hp (by linarith)) (mul_pos hk0 (by linarith))
  have ha' : a < 1 := by
    unfold a
    rw [div_lt_iff₀ (mul_pos hk0 (show 0 < n-1 by linarith))]
    linarith
  let y := √n*a
  have hy0 := mul_pos hr ha
  have hy : y ∈ band n := ⟨(neg_lt_zero.mpr hr).trans hy0, mul_lt_of_lt_one_right hr ha'⟩
  have hb : J n n y ≤ √n*q n n y := by
    rw [← J_integral hp hm hy,q,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hy.2.le
      ((continuous_id'.fun_mul (f_cont n hm)).intervalIntegrable _ _)
      ((continuous_const.fun_mul (f_cont n hm)).intervalIntegrable _ _)
    exact fun z hz => mul_le_mul_of_nonneg_right hz.2 (rpow_nonneg (rad_nonneg hp hy hz) _)
  let g := fun z => z*R n n z
  have hg : ContinuousOn g (Icc 0 y) := fun z hz =>
    ((hasDerivAt_id' z).fun_mul (R_deriv hp hm (mid h0 hy hz))).continuousAt.continuousWithinAt
  have hag : a ≤ g y := by
    unfold g R
    rw [← mul_div_assoc,le_div_iff₀ (J_pos hp hm hy)]
    unfold y
    unfold y at hb
    linarith only [mul_le_mul_of_nonneg_left hb ha.le]
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc hy0.le hg
    (show a ∈ Icc (g 0) (g y) from ⟨by simpa [g] using ha.le,hag⟩)
  have hz' := mid h0 hy hz
  have hz0 : 0 < z := hz.1.lt_of_ne (by intro h; subst z; simp [g] at he; linarith)
  have hzK : H n z = K*L n z := by
    have hn1 : 0 < n-1 := by linarith
    rw [L_formula, mul_assoc ((n-1)/n), show z*R n n z = a from he]
    unfold a
    field_simp
    ring
  have hlt {u v : ℝ} (hu : u ∈ band n) (hv : v ∈ band n)
      (huK : H n u = K*L n u) (hvK : H n v = K*L n v) : ¬u < v := by
    intro huv
    have h := H_strict hn hu hv huv
    rw [huK,hvK] at h
    exact h.not_ge (mul_le_mul_of_nonneg_left (order hn hu hv huv.le).2.2 hk0.le)
  exact ⟨z,⟨hz',hz0,hzK⟩,fun v hv => le_antisymm
    (not_lt.mp (hlt hz' hv.1 hzK hv.2.2)) (not_lt.mp (hlt hv.1 hz' hv.2.2 hzK))⟩

variable {K κ : ℝ}

lemma root_eq (ht : t ∈ band n) (hroot : H n t = K*L n t) :
    K*t*R n n t = n*(K-1)/(n-1) := by
  have hp : 0 < n := by linarith
  have hm : 0 < n-1 := by linarith
  have hh := H_pos hn ht
  rw [L_formula,← mul_assoc,mul_comm K,mul_assoc] at hroot
  have he : 1 = K*(1-(n-1)/n*t*R n n t) :=
    mul_left_cancel₀ hh.ne' (by rw [mul_one]; exact hroot)
  field_simp at he ⊢
  linarith only [he]

lemma root_C (ht : t ∈ band n) (hroot : H n t = K*L n t) :
    C n t*L n t*(n*(K-1)/(n-1)-t^2) = t := by
  have hq := q_pos (by linarith) (by linarith : 2 < n-1) ht
  have ha := A_pos (by linarith) (by linarith : 2 < n-1) ht
  have he : slope n t*(H n t-t) = R n n t-L n t := by
    unfold slope gap H L
    field_simp
    unfold A
    ring
  have h := congrArg (fun a => a*(H n t-t)) (C_eq hn ht)
  rw [priceSlope_eq hn ht] at h
  have hc : C n t*(H n t*R n n t-L n t*t) = 1 := by
    linarith only [h,congrArg (fun a => C n t*H n t*a) he]
  rw [← root_eq hn ht hroot]
  rw [hroot] at hc
  linarith only [congrArg (fun a => a*t) hc]

lemma tilted_mean (ht : t ∈ band n) (hk : 1 < K) (hkn : K < n)
    (hroot : H n t = K*L n t) (hκ : κ = (n-1)*K/(n-K)) :
    J n n t = κ*(t/(κ-1))*q n n t := by
  have hp : 0 < n := by linarith
  have hm : 0 < n-1 := by linarith
  have hk0 : 0 < K := by linarith
  have hd : 0 < n-K := by linarith
  have hk1 : 1 < κ := by
    rw [hκ,lt_div_iff₀ hd]; nlinarith
  have hk2 : 0 < κ-1 := by linarith
  have he := root_eq hn ht hroot
  rw [R] at he
  have hj := J_pos hp (by linarith : 2 < n) ht
  field_simp at he
  have he' : (κ-1)*J n n t = κ*t*q n n t := by
    rw [hκ]
    field_simp
    linarith only [he]
  field_simp
  linarith only [he']

/-- Both root bounds from the nonnegative variance and the integrated
survival estimate. The dimension is real and only `3 < n` is needed. -/
theorem root_bounds (ht : t ∈ band n) (hk : 1 < K) (hkn : K < n)
    (hroot : H n t = K*L n t) (hκ : κ = (n-1)*K/(n-K)) :
    (κ-1)^2/(κ+1+(κ^2+1)/n) ≤ t^2 ∧ t^2 ≤ (κ-1)^2/(κ+κ^2/n) := by
  have hp : 0 < n := by linarith
  have hm : 2 < n := by linarith
  have hq := q_pos hp hm ht
  have hk1 : 1 < κ := by
    rw [hκ,lt_div_iff₀ (by linarith : 0 < n-K)]; nlinarith
  have hk2 : 0 < κ-1 := by linarith
  have hk0 : 0 < κ := by linarith
  let u := t/(κ-1)
  have hu : t = (κ-1)*u := (mul_div_cancel₀ _ hk2.ne').symm
  have hj : J n n t = κ*u*q n n t := tilted_mean hn ht hk hkn hroot hκ
  have h2 := tilted_second hp hm ht
  have hv := variance hp hm ht (κ*u)
  unfold B A at h2
  rw [hj] at h2 hv
  field_simp at h2 hv
  constructor
  · rw [div_le_iff₀ (by positivity)]
    field_simp
    rw [hu] at h2 ⊢
    have haux : n ≤ u^2*(κ*n+n+κ^2+1) := by linarith only [h2]
    linarith only [mul_le_mul_of_nonneg_left haux (sq_nonneg (κ-1))]
  rw [le_div_iff₀ (by positivity)]
  field_simp
  rw [hu] at hv hq ⊢
  have haux : u^2*(κ*n+κ^2) ≤ n := by
    apply le_of_mul_le_mul_left _ hq
    linarith only [hv]
  linarith only [mul_le_mul_of_nonneg_left haux (sq_nonneg (κ-1))]

lemma mean_upper (ht : t ∈ band n) (ht0 : 0 < t) :
    H n t ≤ t + rad n t / ((n-3)*t) := by
  have hp : 0 < n := by linarith
  have hm : 2 < n-1 := by linarith
  have hf := f_pos (m := n-1) hp ht
  have hq := q_pos hp hm ht
  have ha := A_pos hp hm ht
  have hd := mul_pos (show 0 < n-3 by linarith) ht0
  have h1 := mul_le_mul_of_nonneg_right (hazard_floor hp hm ht) ha.le
  have h2 := mul_le_mul_of_nonneg_left (excess_hazard hp hm ht) (rad_pos hp ht).le
  unfold H
  field_simp
  apply le_of_mul_le_mul_left _ hq
  unfold A at h1 h2
  linarith only [h1,h2]

omit hn in
/-- Initial hazard controls the mean of the Gaussian chamber coefficient.
Only the right derivative is used at the boundary. -/
theorem survival_product {S : ℝ → ℝ} {h : ℝ} (hh : 0 < h) (h0 : S 0 = 1)
    (hd : HasDerivWithinAt S (-h) (Ici 0) 0)
    (hc : ConcaveOn ℝ (Ici 0) (fun z => log (S z)))
    (hi : IntegrableOn S (Ioi 0)) :
    h * (∫ z in Ioi (0 : ℝ), S z) ≤ 1 := by
  have hn' := neg_lt_zero.mpr hh
  have hb : (∫ z in Ioi (0 : ℝ), S z) ≤ ∫ z in Ioi (0 : ℝ), exp (-h*z) := by
    apply setIntegral_mono_on hi (integrableOn_exp_mul_Ioi hn' 0) measurableSet_Ioi
    intro z hz
    have hz' : 0 < z := hz
    rcases le_or_gt (S z) 0 with hs|hs
    · exact hs.trans (exp_pos _).le
    rw [← log_le_iff_le_exp hs]
    have he := hc.slope_le_of_hasDerivWithinAt (mem_Ici.mpr le_rfl) (mem_Ici.mpr hz'.le) hz'
      (hd.log (by rw [h0]; norm_num))
    rw [slope_def_field,h0,log_one,sub_zero,sub_zero,div_one,div_le_iff₀ hz'] at he
    exact he
  rw [integral_exp_mul_Ioi hn' 0,mul_zero,exp_zero,neg_div_neg_eq] at hb
  exact (le_div_iff₀' hh).mp hb

/-- Passage back to spherical chamber means. `r` is the mean radial
multiplier, `S` the coefficient survival under the Gaussian chamber law. -/
theorem chamber_product {S : ℝ → ℝ} {h l r : ℝ} (hh : 0 < r*h)
    (hr : (n-1)/n ≤ r^2) (h0 : S 0 = 1)
    (hd : HasDerivWithinAt S (-(r*h)) (Ici 0) 0)
    (hc : ConcaveOn ℝ (Ici 0) (fun z => log (S z)))
    (hi : IntegrableOn S (Ioi 0)) (hl : (∫ z in Ioi (0 : ℝ), S z) = r*l) :
    h*l ≤ n/(n-1) := by
  have hp : 0 < n := by linarith
  have hm : 0 < n-1 := by linarith
  have he := survival_product hh h0 hd hc hi
  rw [hl] at he
  rcases le_or_gt (h*l) 0 with hneg|hpos
  · exact hneg.trans (div_pos hp hm).le
  have h1 := mul_le_mul_of_nonneg_right hr hpos.le
  rw [div_mul_eq_mul_div] at h1
  rw [le_div_iff₀ hm]
  have h2 : (n-1)*(h*l)/n ≤ 1 := by linarith only [he,h1]
  rw [div_le_iff₀ hp] at h2
  linarith only [h2]

end SphericalCovering.SignedTangent
