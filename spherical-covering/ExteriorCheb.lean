module

public import ExteriorC16Coefficients
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Data.Nat.Dist

@[expose] public section

/-! Chebyshev modes on the unit interval. Differentiating as polynomials
rather than as cosines keeps the sharp bounds valid at both endpoints. -/
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16
open Real Set Polynomial Polynomial.Chebyshev

lemma cheb_eq_eval (x : ℝ) (k : ℕ) : cheb x k = (T ℝ k).eval x := by
  induction k using Nat.twoStepInduction with
  | zero => simp [cheb]
  | one => simp [cheb]
  | more k h₀ h₁ =>
    rw [cheb,h₀,h₁]
    push_cast
    rw [T_add_two,eval_sub,eval_mul,eval_mul,eval_ofNat,eval_X]

/-- Product-to-sum with no restriction on the argument or ordering of degrees. -/
theorem cheb_mul (x : ℝ) (i j : ℕ) :
    2*cheb x i*cheb x j = cheb x (i+j) + cheb x (Nat.dist i j) := by
  have h : T ℝ (Nat.dist i j) = T ℝ ((i:ℤ)-j) := by
    rcases le_total i j with hij | hji
    · rw [Nat.dist_eq_sub_of_le hij,Nat.cast_sub hij,← neg_sub (i:ℤ),T_neg]
    rw [Nat.dist_eq_sub_of_le_right hji,Nat.cast_sub hji]
  simp only [cheb_eq_eval,h,Nat.cast_add]
  simpa only [eval_mul,eval_ofNat,eval_add] using congrArg (eval x) (T_mul_T ℝ i j)

/-- The same point of the unit circle works simultaneously for every mode. -/
theorem cheb_circle {x : ℝ} (hx : |x| ≤ 1) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ k : ℕ, 2*(cheb x k : ℂ) = z^k + (z⁻¹)^k := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  let θ := Real.arccos x
  have he : Real.cos θ = x := Real.cos_arccos hl hu
  refine ⟨Complex.exp ((θ:ℂ)*Complex.I),by simp,fun k => ?_⟩
  have hk : cheb x k = Real.cos (k*θ) := by rw [← cheb_cos,he]
  rw [hk,Complex.ofReal_cos,Complex.two_cos,neg_mul,Complex.exp_neg,
    Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc,Complex.exp_nat_mul,inv_pow]

def cheb01 (k : ℕ) (z : ℝ) := cheb (2*z-1) k

/-- `U_{k-1}`; its degree-zero index is the zero polynomial. -/
def companion (k : ℕ) (z : ℝ) := (U ℝ ((k:ℤ)-1)).eval (2*z-1)

lemma companion_step (k : ℕ) : companion (k+2) =
    fun z => 2*cheb01 (k+1) z + companion k z := by
  funext z
  have h := U_eq_two_mul_T_add_U ℝ ((k:ℤ)-1)
  rw [show (k:ℤ)-1+2 = k+1 by ring] at h
  unfold companion cheb01
  rw [cheb_eq_eval]
  push_cast
  rw [show (k:ℤ)+2-1 = k+1 by ring,h,eval_add,eval_mul,eval_ofNat]

private lemma rescale_deriv (z : ℝ) : HasDerivAt (fun y : ℝ => 2*y-1) 2 z := by
  simpa using ((hasDerivAt_id' z).const_mul 2).sub_const 1

private lemma companion_deriv (k : ℕ) (z : ℝ) :
    HasDerivAt (companion k) (deriv (companion k) z) z :=
  (((U ℝ ((k:ℤ)-1)).hasDerivAt _).comp z (rescale_deriv z)).differentiableAt.hasDerivAt

lemma mode_deriv (k : ℕ) (z : ℝ) :
    HasDerivAt (cheb01 k) (2*k*companion k z) z := by
  have he : cheb01 k = (fun x => (T ℝ k).eval x) ∘ (fun y : ℝ => 2*y-1) := by
    funext y
    exact cheb_eq_eval _ _
  rw [he]
  refine (((T ℝ k).hasDerivAt _).comp z (rescale_deriv z)).congr_deriv ?_
  rw [T_derivative_eq_U,eval_mul,eval_intCast,Int.cast_natCast]
  unfold companion
  ring

lemma cheb01_deriv (k : ℕ) (z : ℝ) : HasDerivAt (cheb01 k) (deriv (cheb01 k) z) z :=
  (mode_deriv k z).differentiableAt.hasDerivAt

private lemma mode_second (k : ℕ) (z : ℝ) :
    HasDerivAt (deriv (cheb01 k)) (2*k*deriv (companion k) z) z := by
  rw [show deriv (cheb01 k) = fun y => 2*k*companion k y from funext fun y => (mode_deriv k y).deriv]
  exact (companion_deriv k z).const_mul _

lemma cheb01_second (k : ℕ) (z : ℝ) :
    HasDerivAt (deriv (cheb01 k)) (deriv (deriv (cheb01 k)) z) z :=
  (mode_second k z).differentiableAt.hasDerivAt

variable {z : ℝ}

lemma cheb01_bound (k : ℕ) (hz : z ∈ Icc (0:ℝ) 1) : |cheb01 k z| ≤ 1 :=
  cheb_bound (by rw [abs_le];constructor <;> linarith [hz.1,hz.2] : |2*z-1| ≤ 1) k

private lemma companion_bound (k : ℕ) (hz : z ∈ Icc (0:ℝ) 1) : |companion k z| ≤ k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [companion]
  | one => simp [companion]
  | more k h₀ _ =>
    rw [companion_step]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    push_cast
    linarith only [h₀,cheb01_bound (k+1) hz]

lemma cheb01_deriv_bound (k : ℕ) (hz : z ∈ Icc (0:ℝ) 1) :
    |deriv (cheb01 k) z| ≤ 2*(k:ℝ)^2 := by
  rw [(mode_deriv k z).deriv,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*(k:ℝ))]
  exact (mul_le_mul_of_nonneg_left (companion_bound k hz) (by positivity)).trans_eq (by ring)

private lemma companion_deriv_bound (k : ℕ) (hz : z ∈ Icc (0:ℝ) 1) :
    |deriv (companion k) z| ≤ 2*k*((k:ℝ)^2-1)/3 := by
  induction k using Nat.twoStepInduction with
  | zero => simp [show companion 0 = fun _ => 0 by funext x; simp [companion]]
  | one => simp [show companion 1 = fun _ => 1 by funext x; simp [companion]]
  | more k h₀ _ =>
    have hd := ((cheb01_deriv (k+1) z).const_mul 2).fun_add (companion_deriv k z)
    rw [companion_step,hd.deriv]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have h := cheb01_deriv_bound (k+1) hz
    push_cast at h ⊢
    linarith only [h,h₀]

lemma cheb01_second_bound (k : ℕ) (hz : z ∈ Icc (0:ℝ) 1) :
    |deriv (deriv (cheb01 k)) z| ≤ 4*(k:ℝ)^2*((k:ℝ)^2-1)/3 := by
  rw [(mode_second k z).deriv,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*(k:ℝ))]
  exact (mul_le_mul_of_nonneg_left (companion_deriv_bound k hz) (by positivity)).trans_eq (by ring)

theorem cheb01_bounds (k : ℕ) (hz : z ∈ Icc (0:ℝ) 1) :
    HasDerivAt (cheb01 k) (deriv (cheb01 k) z) z ∧
    HasDerivAt (deriv (cheb01 k)) (deriv (deriv (cheb01 k)) z) z ∧
    |cheb01 k z| ≤ 1 ∧ |deriv (cheb01 k) z| ≤ 2*(k:ℝ)^2 ∧
    |deriv (deriv (cheb01 k)) z| ≤ 4*(k:ℝ)^2*((k:ℝ)^2-1)/3 :=
  ⟨cheb01_deriv k z,cheb01_second k z,cheb01_bound k hz,cheb01_deriv_bound k hz,
    cheb01_second_bound k hz⟩

end SphericalCovering.AngularLoss.Exterior.C16
