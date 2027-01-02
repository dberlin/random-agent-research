module

public import AngularConditional
public import AngularTest
public import SignedTangent
public import Mathlib.MeasureTheory.Function.JacobianOneDim

@[expose] public section

noncomputable section
namespace SphericalCovering.AngularLoss
open MeasureTheory Real Module
open scoped RealInnerProductSpace

variable {n : ℕ} {K x t : ℝ}

/-! The change of variable `z = (x+y)Z` turns a deleted ray into a spherical
cap with signed cutoff `x`. Its inverse has `Z = √((n-z²)/(n-x²))`. -/

open SignedTangent

private def rayZArg (n : ℕ) (x y : ℝ) := 1 + (2*x*y + y^2) / (n : ℝ)
private def raySphere (n : ℕ) (x y : ℝ) := (x+y) / √(rayZArg n x y)

def angularTailWeight (n : ℕ) (x : ℝ) := rad n x / n * f n (n-1) x

private theorem rayZArg_pos (hn : 0 < (n : ℝ)) (hx : x ∈ band n) (y : ℝ) :
    0 < rayZArg n x y := by
  have h := rad_pos hn hx
  unfold rayZArg
  unfold rad at h
  field_simp
  nlinarith [sq_nonneg (x+y)]

private theorem raySphere_deriv (hn : 0 < (n : ℝ)) (hx : x ∈ band n) (y : ℝ) :
    HasDerivAt (raySphere n x) (rad n x / n * angularZ n x y ^ 3) y := by
  have hp := rayZArg_pos hn hx y
  have hy := hasDerivAt_id' y
  have ha : HasDerivAt (rayZArg n x) ((2*x+2*y)/n) y := by
    exact ((((hy.const_mul (2*x)).add (hy.pow 2)).div_const (n : ℝ)).const_add 1).congr_deriv
      (by ring)
  refine ((hy.const_add x).fun_div (ha.sqrt hp.ne') (sqrt_pos.mpr hp).ne').congr_deriv ?_
  change (1 * √(rayZArg n x y) - (x+y) * (((2*x+2*y)/n)/(2*√(rayZArg n x y)))) /
      √(rayZArg n x y)^2 = rad n x / n * (√(rayZArg n x y))⁻¹ ^ 3
  have hp' := sqrt_pos.mpr hp
  field_simp
  rw [sq_sqrt hp.le]
  unfold rayZArg rad
  field_simp
  ring

private theorem raySphere_rad (hn : 0 < (n : ℝ)) (hx : x ∈ band n) (y : ℝ) :
    rad n (raySphere n x y) = rad n x / rayZArg n x y := by
  have hp := rayZArg_pos hn hx y
  rw [rad, raySphere, div_pow, sq_sqrt hp.le]
  field_simp
  unfold rayZArg rad
  field_simp
  ring

private theorem raySphere_image (hn : 0 < (n : ℝ)) (hx : x ∈ band n) :
    raySphere n x '' Set.Ioi 0 = Set.Ioo x (√n) ∧ Function.Injective (raySphere n x) := by
  have hmono : StrictMono (raySphere n x) := by
    apply strictMono_of_deriv_pos
    intro y
    rw [(raySphere_deriv hn hx y).deriv]
    have hz : 0 < angularZ n x y := inv_pos.mpr (sqrt_pos.mpr (rayZArg_pos hn hx y))
    exact mul_pos (div_pos (rad_pos hn hx) hn) (pow_pos hz _)
  have hzero : raySphere n x 0 = x := by simp [raySphere, rayZArg]
  refine ⟨Set.ext fun z => ⟨?_, ?_⟩, hmono.injective⟩
  · rintro ⟨y, hy, rfl⟩
    have h : 0 < rad n (raySphere n x y) := by
      rw [raySphere_rad hn hx y]
      exact div_pos (rad_pos hn hx) (rayZArg_pos hn hx y)
    have hl := hmono (show 0 < y from hy)
    rw [hzero] at hl
    exact ⟨hl, (le_abs_self _).trans_lt (Real.lt_sqrt (abs_nonneg _ ) |>.mpr
      (by rw [sq_abs]; exact sub_pos.mp h))⟩
  · intro hz
    have hz' : z ∈ band n := ⟨hx.1.trans hz.1, hz.2⟩
    have h₁ := rad_pos hn hx
    have h₂ := rad_pos hn hz'
    let a := rad n x / rad n z
    have ha : 0 < a := div_pos h₁ h₂
    let y := z * √a - x
    have he : raySphere n x y = z := by
      have hy : x+y = z*√a := by unfold y; ring
      have hb : rayZArg n x y = a := by
        have he : (x+y)^2 = z^2*a := by rw [hy,mul_pow,sq_sqrt ha.le]
        have hc : a * ((n : ℝ) - z^2) = (n : ℝ) - x^2 := div_mul_cancel₀ _ h₂.ne'
        unfold rayZArg
        field_simp
        linarith only [he,hc]
      rw [raySphere, hy, hb, mul_div_cancel_right₀ _ (sqrt_pos.mpr ha).ne']
    exact ⟨y, hmono.lt_iff_lt.mp (by rw [hzero, he]; exact hz.1), he⟩

private theorem raySphere_density (hn : 0 < (n : ℝ)) (hx : x ∈ band n) (y : ℝ) :
    angularZ n x y ^ 3 * f n (n-1) (raySphere n x y) = f n (n-1) x * angularKernel n x y := by
  have hp := rayZArg_pos hn hx y
  change (√(rayZArg n x y))⁻¹ ^ 3 * f n (n-1) (raySphere n x y) =
    f n (n-1) x * (rayZArg n x y) ^ (-(n : ℝ)/2)
  rw [f, f, raySphere_rad hn hx, div_rpow (rad_pos hn hx).le hp.le, sqrt_eq_rpow,
    ← Real.rpow_neg hp.le, ← Real.rpow_mul_natCast hp.le,
    div_eq_mul_inv _ ((rayZArg n x y) ^ (((n : ℝ)-1-2)/2)), ← Real.rpow_neg hp.le,
    mul_left_comm, ← Real.rpow_add hp]
  congr 2
  ring

/-- The two scalar moments of the ray, with their exact common mass. -/
theorem angular_tail_affine (hn : 3 < (n : ℝ)) (hx : x ∈ band n) (K u v b : ℝ) :
    angularTailWeight n x * (∫ y in Set.Ioi (0 : ℝ),
      (u * (√K * y * angularZ n x y) + v * (√K * (x+y) * angularZ n x y) + b) *
        angularKernel n x y) =
      q n (n-1) x * (u * (√K * L n x) + v * (√K * H n x) + b) := by
  have hp : 0 < (n : ℝ) := by linarith
  have hm : 2 < (n : ℝ)-1 := by linarith
  have hq := q_pos hp hm hx
  have hc := f_cont (n : ℝ) hm
  let g := fun z : ℝ => (z - x * √(((n : ℝ)-z^2)/((n : ℝ)-x^2))) * f n (n-1) z
  let T := fun z => u * √K * g z + v * √K * (z * f n (n-1) z) + b * f n (n-1) z
  have hT : (∫ z in Set.Ioo x (√n), T z) =
      q n (n-1) x * (u * (√K * L n x) + v * (√K * H n x) + b) := by
    have hgc : Continuous g := by unfold g; fun_prop
    have hzc := continuous_id'.fun_mul hc
    unfold T
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.2.le,
      intervalIntegral.integral_add (((continuous_const.fun_mul hgc).fun_add
        (continuous_const.fun_mul hzc)).intervalIntegrable _ _)
        ((continuous_const.fun_mul hc).intervalIntegrable _ _),
      intervalIntegral.integral_add ((continuous_const.fun_mul hgc).intervalIntegrable _ _)
        ((continuous_const.fun_mul hzc).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, J_integral hp hm hx]
    unfold g
    rw [I_integral hn hx, H, L]
    unfold q at hq ⊢
    field_simp
  obtain ⟨he, hi⟩ := raySphere_image hp hx
  rw [← hT, ← he, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun y _ => (raySphere_deriv hp hx y).hasDerivWithinAt) hi.injOn, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  have ha := rayZArg_pos hp hx y
  have hr := rad_pos hp hx
  have hz : 0 < angularZ n x y := inv_pos.mpr (sqrt_pos.mpr ha)
  have he' : √(((n : ℝ) - raySphere n x y ^ 2) / ((n : ℝ)-x^2)) = angularZ n x y := by
    change √(rad n (raySphere n x y) / rad n x) = (√(rayZArg n x y))⁻¹
    rw [raySphere_rad hp hx, div_right_comm, div_self hr.ne', one_div, sqrt_inv]
  have hφ : raySphere n x y = (x+y) * angularZ n x y := by
    rw [raySphere, div_eq_mul_inv]; rfl
  rw [abs_of_pos (mul_pos (div_pos hr hp) (pow_pos hz 3)), smul_eq_mul]
  unfold T g angularTailWeight
  rw [he', mul_assoc (rad n x / n) (f n (n-1) x), mul_left_comm (f n (n-1) x),
    ← raySphere_density hp hx y]
  rw [hφ]
  ring

theorem angular_tail_mass (hn : 3 < (n : ℝ)) (hx : x ∈ band n) :
    angularTailWeight n x * angularM n x = q n (n-1) x := by
  simpa only [angularM, zero_mul, zero_add, one_mul, mul_one] using
    angular_tail_affine hn hx 1 0 0 1

theorem angular_tail_price (hn : 3 < (n : ℝ)) (hx : x ∈ band n) :
    angularTailWeight n x * (2 * angularM n 0 * angularG₀ n x) = 2 * q n (n-1) 0 := by
  have hp : 0 < (n : ℝ) := by linarith
  have hx' := rad_pos hp hx
  have h0 : (0 : ℝ) ∈ band n := by rw [band, Set.mem_Ioo]; constructor <;> simp [hp]
  have hwt : angularTailWeight n x * angularG₀ n x = angularTailWeight n 0 := by
    have hd : 1 - x^2 / (n : ℝ) = rad n x / n := by unfold rad; field_simp
    have h₀ : rad n 0 = n := by simp [rad]
    have hd' : 0 < rad n x / n := div_pos hx' hp
    have h : rad n x = (n : ℝ) * (rad n x / n) := (mul_div_cancel₀ _ hp.ne').symm
    unfold angularTailWeight f angularG₀
    rw [h₀, div_self hp.ne', one_mul, hd]
    nth_rw 2 [h]
    rw [Real.mul_rpow hp.le hd'.le, mul_left_comm, mul_assoc, mul_assoc, ← Real.rpow_add hd']
    rw [show ((n : ℝ)-1-2)/2 + (-((n:ℝ)-1)/2) = -1 by ring, Real.rpow_neg_one,
      mul_inv_cancel₀ hd'.ne', mul_one]
  rw [← angular_tail_mass hn h0, ← hwt]
  ring

/-- A scalar comparison written entirely on the signed sphere. In particular
the right-hand normalization is independent of the deleted direction. -/
theorem conditional_spherical_le {D : Operator (Fin n)} {d a : ℝ}
    (hn : 3 < (n : ℝ)) (hM : Signed (gram D d a) K) (hs : SymmetricDeformation D)
    (hz : ZeroDiagonal D) (hda : d+a = 1) (hK : 0 < K)
    (hpd : ∀ x ≠ 0, 0 < gramQuadratic D d a x)
    (hig : Integrable (SphericalCovering.density (gramQuadratic D d a))) (i : Fin n)
    (u v b c : ℝ) (hc : ∀ z ∈ band n, u * (√K * L n z) + v * (√K * H n z) + b ≤
      c * (2 * q n (n-1) 0) / q n (n-1) z) :
    let μ := angularMean D d a K
    u * μ i + v * gram D d a μ i + b ≤ c * rayMean (gramQuadratic D d a) i := by
  have hn' : 1 < n := by exact_mod_cast (by linarith : 1 < (n : ℝ))
  have hp : 0 < (n : ℝ) := by linarith
  apply conditional_affine_le hn' hM hs hz hda hK hpd hig
  intro z hz' _
  have hzb : z ∈ band n := abs_lt.mp ((Real.lt_sqrt (abs_nonneg _)).mpr (by rwa [sq_abs]))
  have hw : 0 < angularTailWeight n z := mul_pos (div_pos (rad_pos hp hzb) hp) (f_pos hp hzb)
  apply le_of_mul_le_mul_left _ hw
  rw [angular_tail_affine hn hzb, mul_left_comm _ c, angular_tail_price hn hzb, mul_comm]
  exact (le_div_iff₀ (q_pos hp (by linarith : 2 < (n : ℝ)-1) hzb)).mp (hc z hzb)

def tangentCoordinate (G : (Fin n → ℝ) → (Fin n → ℝ)) (K ℓ : ℝ)
    (μ : Fin n → ℝ) (i : Fin n) := G μ i / (K * ℓ) - 1

def tangentExcess (G : (Fin n → ℝ) → (Fin n → ℝ)) (K β : ℝ)
    (μ F : Fin n → ℝ) (i : Fin n) := F i + β * (K * μ i - G μ i)

def tangentRoot (n : ℕ) (K t : ℝ) := √K * L n t
def tangentValue (n : ℕ) (c t : ℝ) := c * (2 * q n (n-1) 0) / q n (n-1) t
def tangentBeta (n : ℕ) (K c t : ℝ) := tangentValue n c t * C n t * L n t / √K

/-- The normalized value at the centre agrees with the power-kernel
normalization of the manuscript when `c = L₀ / (2 M(0))`. -/
theorem tangentValue_eq (hn : 3 < (n : ℝ)) (ht : t ∈ band n) (c : ℝ) :
    tangentValue n c t = c * (2 * angularM n 0) * angularG₀ n t / angularM n t := by
  have hp : 0 < (n : ℝ) := by linarith
  have hw : 0 < angularTailWeight n t := mul_pos (div_pos (rad_pos hp ht) hp) (f_pos hp ht)
  rw [tangentValue, ← angular_tail_price hn ht, ← angular_tail_mass hn ht, mul_left_comm c,
    mul_div_mul_left _ _ hw.ne', mul_assoc c]

/-- The two signed scalar tangents, at the chamber-independent root `t`. -/
theorem spherical_scalar_tangents (hn : 3 < (n : ℝ)) (hK : 0 < K)
    (ht : t ∈ band n) (hroot : H n t = K * L n t) {c : ℝ} (hc : 0 < c)
    (hx : x ∈ band n) :
    let ℓ := tangentRoot n K t
    let β := tangentBeta n K c t
    let u := slope n t
    let h := √K * H n x
    β * (1 + K*u) * (h-K*ℓ) ≤ tangentValue n c x - tangentValue n c t ∧
      ℓ - u * (h-K*ℓ) ≤ √K * L n x := by
  have hp : 0 < (n : ℝ) := by linarith
  have hm : 2 < (n : ℝ)-1 := by linarith
  have h0 : (0 : ℝ) ∈ band n := by rw [band, Set.mem_Ioo]; constructor <;> simp [hp]
  have htq := q_pos hp hm ht
  have hxp := q_pos hp hm hx
  have hf : 0 < tangentValue n c t :=
    div_pos (mul_pos hc (mul_pos two_pos (q_pos hp hm h0))) htq
  have he : tangentValue n c x - tangentValue n c t = tangentValue n c t * e n t x := by
    unfold tangentValue e
    field_simp
  have hr := sqrt_pos.mpr hK
  dsimp only [tangentRoot, tangentBeta]
  constructor
  · rw [he]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (tangentE hn ht hx) hf.le)
    rw [hroot]
    field_simp
  · have h := mul_nonneg hr.le (tangentL hn ht hx)
    rw [hroot] at h
    linarith only [h]

variable {c : ℝ}

/-- The spherical comparison gives both inequalities at every coordinate,
with the excess parametrized directly from the actual mean and price. -/
theorem spherical_tangents {D : Operator (Fin n)} {d a : ℝ} {Q : (Fin n → ℝ) → ℝ}
    (hn : 3 < (n : ℝ)) (hM : Signed (gram D d a) K) (hs : SymmetricDeformation D)
    (hz : ZeroDiagonal D) (hda : d+a = 1) (hK : 0 < K)
    (hpd : ∀ x ≠ 0, 0 < gramQuadratic D d a x)
    (hQ : gramQuadratic D d a = Q) (hig : Integrable (SphericalCovering.density Q))
    (ht : t ∈ band n) (hroot : H n t = K * L n t) (hc : 0 < c) :
    let G := gram D d a
    let μ := angularMean D d a K
    let ℓ := tangentRoot n K t
    let β := tangentBeta n K c t
    let F := fun i => c * rayMean Q i - tangentValue n c t
    Tangents G K ℓ β (slope n t) μ (tangentCoordinate G K ℓ μ) F
      (tangentExcess G K β μ F) := by
  subst Q
  intro G μ ℓ β F
  let u := slope n t
  let v := β * (1 + K*u)
  have hl : 0 < ℓ := mul_pos (sqrt_pos.mpr hK) (L_pos hn ht)
  have hm := mul_pos hK hl
  have hx (i : Fin n) : K * ℓ * tangentCoordinate G K ℓ μ i = G μ i - K * ℓ := by
    rw [tangentCoordinate, mul_sub, mul_div_cancel₀ _ hm.ne', mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    rw [mul_add, mul_one, hx, add_sub_cancel]
  · intro i
    have h := conditional_spherical_le hn hM hs hz hda hK hpd hig i 0 v
      (tangentValue n c t - v * (K * ℓ)) c (by
        intro z hz'
        have e : v * (√K * H n z - K*ℓ) ≤ tangentValue n c z - tangentValue n c t :=
          (spherical_scalar_tangents hn hK ht hroot hc hz').1
        change _ ≤ tangentValue n c z
        linarith only [e])
    rw [hx]
    change v * (G μ i - K * ℓ) ≤ c * rayMean _ i - tangentValue n c t
    unfold G μ
    linarith only [h]
  · intro i
    have h := conditional_spherical_le hn hM hs hz hda hK hpd hig i (-1) (-u)
      (ℓ + u * (K * ℓ)) 0 (by
        intro z hz'
        have e : ℓ - u * (√K * H n z - K*ℓ) ≤ √K * L n z :=
          (spherical_scalar_tangents hn hK ht hroot hc hz').2
        rw [zero_mul, zero_div]
        linarith only [e])
    rw [hx]
    change ℓ - u * (G μ i - K * ℓ) ≤ μ i
    unfold G μ
    linarith only [h]
  · intro i
    unfold tangentExcess
    linarith only [congrArg (fun z => β*z) (hx i)]

private theorem tangent_da (hn : 3 < (n : ℝ)) (K : ℝ) :
    regularD n K + regularA n K = 1 := by
  have h : 0 < (n : ℝ) - 1 := by linarith
  unfold regularD regularA
  field_simp
  ring

/-- The `actual` input of `Calibration`, without assumptions on conditional
moments, price, or centroid. -/
theorem actual_tangents {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B : Basis (Fin n) ℝ E} {r : ℝ} (hn : 3 < (n : ℝ)) (hu : ∀ i, ‖B i‖ = 1)
    (hs : SignedCondition B r) (hK : 0 < K) (he : K = n * Real.cos r ^ 2)
    (ht : t ∈ band n) (hroot : H n t = K * L n t) (hc : 0 < c) :
    let d := regularD n K
    let a := regularA n K
    let D := chamberDeformation B d a
    let G := gram D d a
    let μ := angularMean D d a K
    let ℓ := tangentRoot n K t
    let β := tangentBeta n K c t
    let F := fun i => c * rayMean (basisForm B) i - tangentValue n c t
    Tangents G K ℓ β (slope n t) μ (tangentCoordinate G K ℓ μ) F
      (tangentExcess G K β μ F) := by
  intro d a D G μ ℓ β F
  have : FiniteDimensional ℝ E := B.finiteDimensional_of_finite
  have hda := tangent_da hn K
  have hQ : gramQuadratic D d a = basisForm B := by
    funext w
    simp only [D, gramQuadratic, chamber_gram, basisForm, ← real_inner_self_eq_norm_sq]
    conv_rhs => lhs; rw [Basis.equivFun_symm_apply B w]
    rw [sum_inner]
    simp only [real_inner_smul_left]
  exact spherical_tangents hn (chamber_signed hs he d a) (chamber_symmetric B d a)
    (chamber_zero_diagonal hu hda) hda hK (chamber_quadratic_pos B d a) hQ
    (basis_integrable B) ht hroot hc

/-- The `regular` input of `Calibration`, with the same centre and price
normalization as for the actual chamber. -/
theorem regular_tangents (hn : 3 < (n : ℝ)) (hk : 1 < K) (hkn : K < n)
    (ht : t ∈ band n) (hroot : H n t = K * L n t) (hc : 0 < c) :
    let d := regularD n K
    let a := regularA n K
    let G := gram (0 : Operator (Fin n)) d a
    let μ := angularMean 0 d a K
    let ℓ := tangentRoot n K t
    let β := tangentBeta n K c t
    let F := fun i => c * rayMean (regularForm n K) i - tangentValue n c t
    Tangents G K ℓ β (slope n t) μ (tangentCoordinate G K ℓ μ) F
      (tangentExcess G K β μ F) := by
  intro d a G μ ℓ β F
  have hn' : 1 < n := by exact_mod_cast (show 1 < (n : ℝ) by linarith)
  have hK : 0 < K := by linarith
  have hda : d + a = 1 := tangent_da hn K
  have hm : 0 < (n : ℝ) - 1 := by linarith
  have hd : 0 < d := div_pos (sub_pos.mpr hkn) hm
  have ha : 0 < a := div_pos (sub_pos.mpr hk) hm
  have hM : Signed G K := regular_signed hd.le (by
    rw [Fintype.card_fin]
    unfold d a regularD regularA
    field_simp
    ring)
  have hs : SymmetricDeformation (0 : Operator (Fin n)) := by intro x y; simp
  have hz : ZeroDiagonal (0 : Operator (Fin n)) := by intro i; simp
  have hpd : ∀ w ≠ 0, 0 < gramQuadratic 0 d a (w : Fin n → ℝ) := by
    intro w hw
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
    have hsum : 0 < ∑ i, w i ^ 2 := Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
    rw [regular_quadratic]
    positivity
  have hQ : gramQuadratic 0 d a = regularForm n K := by
    funext w
    rw [regular_quadratic, show d = 1-a by linarith]
    rfl
  exact spherical_tangents hn hM hs hz hda hK hpd hQ (regular_integrable hn' hK hkn)
    ht hroot hc

/-- `N` in the scalar certificate, with the same kernel as `angularM`. -/
def angularN (n : ℕ) (x : ℝ) :=
  ∫ y in Set.Ioi (0 : ℝ), angularZ n x y * angularKernel n x y

theorem angular_h_mass (hn : 3 < (n : ℝ)) (hx : x ∈ band n) :
    H n x * ((1 - 1/(n : ℝ)) * angularM n x) = 1 := by
  have hp : 0 < (n : ℝ) := by linarith
  have hm : 2 < (n : ℝ)-1 := by linarith
  have hq := q_pos hp hm hx
  have hw : J n (n-1) x * (1 - 1/(n : ℝ)) = angularTailWeight n x := by
    have h : 0 < (n : ℝ)-1 := by linarith
    unfold J angularTailWeight
    field_simp
  rw [H, div_mul_eq_mul_div, ← mul_assoc, hw, angular_tail_mass hn hx, div_self hq.ne']

theorem angularN_eq (hn : 3 < (n : ℝ)) (hx : x ∈ band n) (hx₀ : x ≠ 0) :
    angularN n x = R n n x := by
  have hp : 0 < (n : ℝ) := by linarith
  have hh := angular_h_mass hn hx
  have hw : 0 < angularTailWeight n x := mul_pos (div_pos (rad_pos hp hx) hp) (f_pos hp hx)
  have h := angular_tail_affine hn hx 1 (-1) 1 0
  simp only [sqrt_one, one_mul, neg_one_mul, add_zero] at h
  have he (y : ℝ) : (-(y * angularZ n x y) + (x+y) * angularZ n x y) * angularKernel n x y =
      x * (angularZ n x y * angularKernel n x y) := by ring
  simp only [he, integral_const_mul, ← angular_tail_mass hn hx] at h
  have hd : (1 - 1/(n : ℝ)) = ((n : ℝ)-1)/n := by field_simp
  rw [hd] at hh
  rw [L_formula] at h
  apply mul_left_cancel₀ hx₀
  apply mul_left_cancel₀ hw.ne'
  unfold angularN
  linarith only [h, congrArg (fun z => angularTailWeight n x * x * R n n x * z) hh]

/-- Exact identification with the certificate formulas at the positive
root. `b₁/qc` is the derivative of the coefficient in the Gram coordinate,
so the nonnegative slope used by `Tangents` is its negative. -/
theorem tangent_center_formulas (hn : 3 < (n : ℝ)) (hK : 0 < K)
    (ht : t ∈ band n) (ht₀ : 0 < t) (hroot : H n t = K * L n t) (c : ℝ) :
    let hc := 1 - 1/(n : ℝ)
    let m := angularM n t
    let ν := angularN n t
    let qc := 1 - hc*t*m
    let b₁ := 1 - hc*ν*(t+m)
    let d₁ := qc - K*b₁
    K*hc*t*ν = K-1 ∧ 0 < qc ∧ 0 < d₁ ∧
    tangentRoot n K t = 1 / (√K*hc*m) ∧
    slope n t = -b₁ / qc ∧
    tangentBeta n K c t = tangentValue n c t * hc*m / (√K*d₁) := by
  intro hc m ν qc b₁ d₁
  have hp : 0 < (n : ℝ) := by linarith
  have hq := q_pos hp (by linarith : 2 < (n : ℝ)-1) ht
  have ha := A_pos hp (by linarith : 2 < (n : ℝ)-1) ht
  have hr := sqrt_pos.mpr hK
  have hh : H n t * (hc*m) = 1 := angular_h_mass hn ht
  have hH := H_pos hn ht
  have he : hc = ((n : ℝ)-1)/n := by unfold hc; field_simp
  have hν : ν = R n n t := angularN_eq hn ht ht₀.ne'
  have hL : L n t = H n t * (1-hc*t*ν) := by rw [he, hν, L_formula]
  have hr₀ : K*hc*t*ν = K-1 := by
    apply mul_left_cancel₀ hH.ne'
    linarith only [hroot, congrArg (fun z => K*z) hL]
  have hqc : H n t * qc = H n t - t := by
    unfold qc
    linarith only [congrArg (fun z => t*z) hh]
  have hqt : 0 < H n t - t := by
    rw [H, div_sub' hq.ne', mul_comm _ t]
    exact div_pos ha hq
  have hqc' : 0 < qc := pos_of_mul_pos_right (hqc.symm ▸ hqt) hH.le
  have hb : H n t * b₁ = L n t - ν := by
    unfold b₁
    linarith only [hL, congrArg (fun z => ν*z) hh]
  have hs : slope n t * (H n t-t) = ν - L n t := by
    rw [hν]
    unfold SignedTangent.slope gap H L
    field_simp
    unfold A
    ring
  have hu : slope n t * qc = -b₁ := by
    apply mul_left_cancel₀ hH.ne'
    linarith only [congrArg (fun z => slope n t * z) hqc, hs, hb]
  have hd : d₁ = qc * (1 + K * slope n t) := by
    unfold d₁
    linarith only [congrArg (fun z => K*z) hu]
  have hd' : 0 < d₁ := by
    rw [hd]
    have := slope_nonneg hn ht
    positivity
  refine ⟨hr₀, hqc', hd', ?_, (eq_div_iff hqc'.ne').mpr hu, ?_⟩
  · have hcm : 0 < hc*m := pos_of_mul_pos_right (hh.symm ▸ zero_lt_one) hH.le
    rw [mul_assoc, eq_div_iff (mul_pos hr hcm).ne', tangentRoot,
      mul_mul_mul_comm, ← sq, sq_sqrt hK.le, ← mul_assoc, ← hroot, hh]
  · have hβ : C n t * L n t * d₁ = hc*m := by
      apply mul_left_cancel₀ hH.ne'
      rw [hh, hd, mul_left_comm, ← mul_assoc (H n t), hqc]
      have h := priceSlope_eq hn ht
      rw [← C_eq hn ht, hroot] at h
      rw [hroot]
      linarith only [h]
    unfold tangentBeta
    rw [eq_div_iff (mul_pos hr hd').ne', ← mul_assoc,
      div_mul_cancel₀ _ hr.ne', mul_assoc (tangentValue n c t), mul_assoc, hβ, mul_assoc]

end SphericalCovering.AngularLoss
