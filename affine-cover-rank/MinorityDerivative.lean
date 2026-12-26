module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # The local polynomial derivative estimate of Theorem 12

To control the second derivative of `P (sin θ / 2)`, symmetrize around each `θ`.
The result is a polynomial in `cos u`. The endpoint derivative comparison with
Chebyshev then gives the needed trigonometric Bernstein estimate, with no
assumption on the signs or the number of coefficients of `P`.
-/

@[expose] public section

namespace AffineCoverRank.MinorityDerivative
open Finset Polynomial Polynomial.Chebyshev Real
noncomputable section

private lemma average_step (x y : ℝ) (n : ℕ) :
    (x + y) * ((x^(n+1) + y^(n+1))/2) - x*y*((x^n+y^n)/2) =
      (x^(n+2)+y^(n+2))/2 := by ring

/-- The two rotated sines are roots of a quadratic with coefficients of degrees
one and two in the cosine of the displacement. -/
private lemma average_monomial (θ : ℝ) (n : ℕ) :
    ∃ Q : ℝ[X], Q.natDegree ≤ n ∧ ∀ u : ℝ, Q.eval (cos u) =
      ((sin (θ+u)/2)^n + (sin (θ-u)/2)^n)/2 := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨1,by simp,by intro u; simp⟩
  | one =>
    refine ⟨C (sin θ / 2) * X, ?_, ?_⟩
    · exact natDegree_mul_le.trans (by simp)
    intro u
    simp only [eval_mul,eval_C,eval_X,pow_one,sin_add,sin_sub]
    ring
  | more n h₀ h₁ =>
    obtain ⟨P,hP,hP'⟩ := h₀
    obtain ⟨Q,hQ,hQ'⟩ := h₁
    let A : ℝ[X] := C (sin θ) * X
    let B : ℝ[X] := C (1/4) * (X^2 - C (cos θ ^ 2))
    have hA : A.natDegree ≤ 1 := natDegree_mul_le.trans (by simp)
    have hB : B.natDegree ≤ 2 := by
      refine natDegree_mul_le.trans ?_
      rw [natDegree_C,zero_add]
      exact (natDegree_sub_le _ _).trans (by simp)
    refine ⟨A * Q - B * P, (natDegree_sub_le _ _).trans (max_le
      (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega))), ?_⟩
    intro u
    have he : A.eval (cos u) = sin (θ+u)/2 + sin (θ-u)/2 := by
      simp only [A,eval_mul,eval_C,eval_X,sin_add,sin_sub]
      ring
    have hf : B.eval (cos u) = sin (θ+u)/2 * (sin (θ-u)/2) := by
      simp only [B,eval_mul,eval_sub,eval_pow,eval_C,eval_X,sin_add,sin_sub]
      linear_combination -(cos u)^2/4 * sin_sq_add_cos_sq θ + (cos θ)^2/4 * sin_sq_add_cos_sq u
    rw [eval_sub,eval_mul,he,eval_mul,hf,hP',hQ']
    exact average_step _ _ _

/-- Symmetrizing the real trigonometric polynomial preserves the degree. -/
private lemma average_poly (θ : ℝ) (P : ℝ[X]) :
    ∃ Q : ℝ[X], Q.natDegree ≤ P.natDegree ∧ ∀ u : ℝ, Q.eval (cos u) =
      (P.eval (sin (θ+u)/2) + P.eval (sin (θ-u)/2))/2 := by
  choose Q hQ he using average_monomial θ
  refine ⟨∑ i ∈ range (P.natDegree+1), C (P.coeff i) * Q i, ?_, ?_⟩
  · refine (natDegree_sum_le _ _).trans (Finset.sup_le fun i hi => ?_)
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C,zero_add]
    exact (hQ i).trans (mem_range_succ_iff.mp hi)
  intro u
  rw [eval_finsetSum,eval_eq_sum_range (p := P),eval_eq_sum_range (p := P),
    ← sum_add_distrib,sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_mul,eval_C,he]
  ring

private lemma endpoint_lower {P : ℝ[X]} {D : ℕ} (hd : P.natDegree ≤ D)
    (hr : ∀ x : ℝ, |x| ≤ 1 → 0 ≤ P.eval x ∧ P.eval x ≤ 2) :
    -(D:ℝ)^2 ≤ (derivative P).eval 1 := by
  have hp : (1-P).degree ≤ (D : WithBot ℕ) := by
    apply degree_le_of_natDegree_le
    exact (natDegree_sub_le _ _).trans (max_le (by simp) hd)
  have hb (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) : |(1-P).eval x| ≤ 1 := by
    rw [eval_sub,eval_one]
    obtain ⟨h₁,h₂⟩ := hr x (abs_le.mpr hx)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have h := eval_iterate_derivative_le_of_forall_abs_le_one (k := 1) (x := 1) le_rfl hp hb
  simp only [Function.iterate_one,map_sub,derivative_one,zero_sub,eval_neg,derivative_T_eval_one,
    Int.cast_natCast] at h
  linarith

private lemma shifted_second {J : ℝ → ℝ} (hJ : Differentiable ℝ J)
    (hJ' : Differentiable ℝ (deriv J)) (θ : ℝ) :
    deriv (deriv (fun u => (J (θ+u) + J (θ-u))/2)) 0 = deriv (deriv J) θ := by
  have h₁ : deriv (fun u => (J (θ+u) + J (θ-u))/2) =
      fun u => (deriv J (θ+u) - deriv J (θ-u))/2 := by
    funext u
    have h := (((hJ (θ+u)).hasDerivAt.comp u ((hasDerivAt_id' u).const_add θ)).add
      ((hJ (θ-u)).hasDerivAt.comp u ((hasDerivAt_id' u).const_sub θ))).div_const 2
    simpa only [Function.comp_def,Pi.add_apply,mul_one,mul_neg,sub_eq_add_neg] using h.deriv
  rw [h₁]
  have h := (((hJ' (θ+0)).hasDerivAt.comp 0 ((hasDerivAt_id' (0:ℝ)).const_add θ)).sub
    ((hJ' (θ-0)).hasDerivAt.comp 0 ((hasDerivAt_id' (0:ℝ)).const_sub θ))).div_const 2
  simp only [Function.comp_def,Pi.sub_apply,mul_neg,mul_one,add_zero,sub_zero] at h
  exact h.deriv.trans (by ring)

private lemma cos_second (Q : ℝ[X]) :
    deriv (deriv (fun u => Q.eval (cos u))) 0 = -(derivative Q).eval 1 := by
  have h₁ : deriv (fun u => Q.eval (cos u)) =
      fun u => (derivative Q).eval (cos u) * -sin u := by
    funext u
    exact ((Q.hasDerivAt (cos u)).comp u (hasDerivAt_cos u)).deriv
  rw [h₁]
  have h := (((derivative Q).hasDerivAt (cos 0)).comp 0 (hasDerivAt_cos 0)).mul
    (hasDerivAt_sin 0).neg
  simpa only [Function.comp_def,Pi.mul_def,Pi.neg_def,sin_zero,cos_zero,mul_zero,neg_zero,
    zero_mul,zero_add,mul_neg,mul_one] using h.deriv

private def wave (P : ℝ[X]) (θ : ℝ) := P.eval (sin θ / 2)

private lemma wave_deriv (P : ℝ[X]) (θ : ℝ) :
    HasDerivAt (wave P) (wave (derivative P) θ * (cos θ/2)) θ :=
  (P.hasDerivAt _).comp θ ((hasDerivAt_sin θ).div_const 2)

private lemma wave_diff (P : ℝ[X]) : Differentiable ℝ (wave P) :=
  fun θ => (wave_deriv P θ).differentiableAt

private lemma wave_diff' (P : ℝ[X]) : Differentiable ℝ (deriv (wave P)) := by
  rw [show deriv (wave P) = fun θ => wave (derivative P) θ * (cos θ/2)
    from funext fun θ => (wave_deriv P θ).deriv]
  exact (wave_diff _).mul (differentiable_cos.div_const 2)

private lemma wave_second_upper {P : ℝ[X]} {D : ℕ} (hd : P.natDegree ≤ D)
    (hr : ∀ x : ℝ, |x| ≤ 1/2 → 0 ≤ P.eval x ∧ P.eval x ≤ 2) (θ : ℝ) :
    deriv (deriv (wave P)) θ ≤ (D:ℝ)^2 := by
  obtain ⟨Q,hQ,h⟩ := average_poly θ P
  have hb (u : ℝ) := hr (sin u/2) (by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right (abs_sin_le_one _) (by norm_num))
  have hq (x : ℝ) (hx : |x| ≤ 1) : 0 ≤ Q.eval x ∧ Q.eval x ≤ 2 := by
    obtain ⟨hl,hu⟩ := abs_le.mp hx
    rw [← cos_arccos hl hu,h]
    constructor <;> linarith [hb (θ+arccos x),hb (θ-arccos x)]
  have he : (fun u => Q.eval (cos u)) =
      fun u => (wave P (θ+u) + wave P (θ-u))/2 := funext h
  rw [← shifted_second (wave_diff P) (wave_diff' P) θ,← he,cos_second]
  linarith only [endpoint_lower (hQ.trans hd) hq]

/-- A nonnegative function of curvature at most `2M` has a small derivative
where its value is small. The tangent bound is global, so there is no endpoint
restriction on the optimizing displacement. -/
private lemma tangent_bound {J : ℝ → ℝ} {M : ℝ} (hM : 0 < M)
    (hJ : Differentiable ℝ J) (hJ' : Differentiable ℝ (deriv J))
    (hl : ∀ x, 0 ≤ J x) (hu : ∀ x, deriv (deriv J) x ≤ 2*M) :
    (deriv J 0)^2 ≤ 4*M*J 0 := by
  let F : ℝ → ℝ := fun x => J x - M*x^2
  have hf (x : ℝ) : HasDerivAt F (deriv J x - 2*M*x) x := by
    convert (hJ x).hasDerivAt.sub (((hasDerivAt_id' x).pow 2).const_mul M) using 1
    norm_num
    ring
  have hd : deriv F = fun x => deriv J x - 2*M*x := funext fun x => (hf x).deriv
  have hf' (x : ℝ) : HasDerivAt (deriv F) (deriv (deriv J) x - 2*M) x := by
    rw [hd]
    simpa only [mul_one,Pi.sub_def] using
      (hJ' x).hasDerivAt.sub ((hasDerivAt_id' x).const_mul (2*M))
  have hc : ConcaveOn ℝ Set.univ F := concaveOn_univ_of_deriv2_nonpos
    (fun x => (hf x).differentiableAt) (fun x => (hf' x).differentiableAt)
    (fun x => (hf' x).deriv.trans_le (sub_nonpos.mpr (hu x)))
  have ht (x : ℝ) : F x ≤ F 0 + deriv J 0 * x := by
    have h0 : HasDerivAt F (deriv J 0) 0 := by simpa using hf 0
    rcases lt_trichotomy 0 x with h|rfl|h
    · have h1 := hc.slope_le_of_hasDerivAt (Set.mem_univ _) (Set.mem_univ _) h h0
      rw [slope_def_field,sub_zero,div_le_iff₀ h] at h1
      linarith
    · simp
    · have h1 := hc.le_slope_of_hasDerivAt (Set.mem_univ _) (Set.mem_univ _) h h0
      rw [slope_def_field,le_div_iff₀ (sub_pos.mpr h)] at h1
      linarith
  let x := -deriv J 0 / (2*M)
  have h1 : 0 ≤ J 0 + deriv J 0 * x + M*x^2 := by
    have h2 := ht x
    unfold F at h2
    linarith [hl x]
  unfold x at h1
  field_simp at h1
  linarith

/-- Bernstein's local estimate in the normalization used for the minority
indicator. The left hand side is the actual derivative at the origin. -/
theorem nonnegative_derivative {P : ℝ[X]} {D : ℕ} (hD : 0 < D) (hd : P.natDegree ≤ D)
    (hr : ∀ x : ℝ, |x| ≤ 1/2 → 0 ≤ P.eval x ∧ P.eval x ≤ 2) :
    |(derivative P).eval 0| ≤ 4*D*√(P.eval 0) := by
  have h0 : 0 ≤ P.eval 0 := (hr _ (by norm_num)).1
  have hnonneg (u : ℝ) : 0 ≤ wave P u := (hr (sin u/2) (by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right (abs_sin_le_one _) (by norm_num))).1
  have h := tangent_bound (M := (D:ℝ)^2) (by positivity) (wave_diff P) (wave_diff' P)
    hnonneg (fun x => (wave_second_upper hd hr x).trans (by linarith [sq_nonneg (D:ℝ)]))
  rw [(wave_deriv P 0).deriv] at h
  simp only [wave,sin_zero,zero_div,cos_zero] at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt h0]
  linarith only [h]

#check nonnegative_derivative
#print axioms nonnegative_derivative

/-- Keep precisely the coefficients of order at most `D`. -/
def low (P : ℝ[X]) (D : ℕ) :=
  ∑ j ∈ P.support, if j ≤ D then monomial j (P.coeff j) else 0

lemma low_degree (P : ℝ[X]) (D : ℕ) : (low P D).natDegree ≤ D := by
  refine (natDegree_sum_le _ _).trans (Finset.sup_le fun j _ => ?_)
  rw [Function.comp_apply]
  split
  · exact (natDegree_monomial_le _).trans ‹j ≤ D›
  · simp

lemma low_coeff (P : ℝ[X]) {D i : ℕ} (hi : i ≤ D) : (low P D).coeff i = P.coeff i := by
  rw [low,finsetSum_coeff]
  rw [sum_eq_single i]
  · simp [hi]
  · intro j _ hj
    split
    · simp [coeff_monomial,Ne.symm hj]
    · simp
  intro h
  simp [hi,notMem_support_iff.mp h]

/-- The discarded tail is controlled by the coefficient norm of the input,
even when its degree is much larger than `D`. -/
lemma low_error (P : ℝ[X]) (D : ℕ) {x : ℝ} (hx : |x| ≤ 1/2) :
    |P.eval x - (low P D).eval x| ≤
      (∑ i ∈ P.support, |P.coeff i|) / 2^D := by
  rw [low,eval_finsetSum,eval_eq_sum (p := P),Polynomial.sum_def,← sum_sub_distrib,sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  split
  · rw [eval_monomial,sub_self,abs_zero]
    positivity
  · rename_i hi
    rw [eval_zero,sub_zero,abs_mul,abs_pow,div_eq_mul_inv,← one_div,← one_div_pow]
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (abs_nonneg _) hx i).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_of_not_ge hi)))
      (abs_nonneg _)

/-- The derivative estimate with an arbitrary (positive) cutoff whose
exponential dominates the actual coefficient norm divided by the error. -/
theorem derivative_at_cutoff {P : ℝ[X]} {D : ℕ} {q ε : ℝ}
    (he : 0 < ε) (he' : ε ≤ 1/4) (hD : 0 < D)
    (hcost : (∑ i ∈ P.support, |P.coeff i|) ≤ ε * 2^D)
    (hr : ∀ x : ℝ, |x| ≤ 1 → -ε ≤ P.eval x ∧ P.eval x ≤ 1+ε)
    (hq : P.eval 0 ≤ q+ε) :
    |(derivative P).eval 0| ≤ 4*D*√(q+3*ε) := by
  let R := low P D + C (2*ε)
  have hd : R.natDegree ≤ D := (natDegree_add_le _ _).trans
    (max_le (low_degree P D) (by rw [natDegree_C]; exact Nat.zero_le _))
  have hr' (x : ℝ) (hx : |x| ≤ 1/2) : 0 ≤ R.eval x ∧ R.eval x ≤ 2 := by
    have htail := abs_le.mp ((low_error P D hx).trans ((div_le_iff₀ (by positivity)).mpr hcost))
    obtain ⟨hl,hu⟩ := hr x (by linarith)
    rw [show R = low P D + C (2*ε) from rfl,eval_add,eval_C]
    constructor <;> linarith
  have h0 : R.eval 0 ≤ q+3*ε := by
    unfold R
    rw [eval_add,eval_C,← coeff_zero_eq_eval_zero,low_coeff P (Nat.zero_le _),
      coeff_zero_eq_eval_zero]
    linarith
  have h1 : (derivative P).eval 0 = (derivative R).eval 0 := by
    unfold R
    rw [map_add,derivative_C,add_zero,← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero,
      coeff_derivative,coeff_derivative,low_coeff P (show 0+1 ≤ D from hD)]
  rw [h1]
  exact (nonnegative_derivative hD hd hr').trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h0) (by positivity))

/-- Base-two cutoff; all logarithms of coefficient norms are taken only
after division by a positive tolerance. -/
def cutoff (K ε : ℝ) := ⌈Real.logb 2 (K/ε)⌉₊

lemma cutoff_pos {K ε : ℝ} (he : 0 < ε) (hk : ε < K) : 0 < cutoff K ε :=
  Nat.ceil_pos.mpr (Real.logb_pos (by norm_num) ((one_lt_div he).mpr hk))

lemma cutoff_cost {K ε : ℝ} (he : 0 < ε) (hk : ε < K) : K ≤ ε * 2^(cutoff K ε) := by
  have h₁ : Real.logb 2 (K/ε) ≤ (cutoff K ε : ℝ) := Nat.le_ceil _
  have h₂ := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2)
    (div_pos (he.trans hk) he)).mp h₁
  rw [Real.rpow_natCast,div_le_iff₀ he,mul_comm] at h₂
  exact h₂

/-- Theorem 12, polynomial step. The input can have arbitrary real
coefficients and arbitrary degree; only its coefficient sum enters the cutoff. -/
theorem minority_derivative {P : ℝ[X]} {K ε q : ℝ}
    (he : 0 < ε) (he' : ε ≤ 1/4) (hk : ε < K)
    (hK : (∑ i ∈ P.support, |P.coeff i|) ≤ K)
    (hr : ∀ x : ℝ, |x| ≤ 1 → -ε ≤ P.eval x ∧ P.eval x ≤ 1+ε)
    (hq : P.eval 0 ≤ q+ε) :
    |(derivative P).eval 0| ≤ 4*(cutoff K ε : ℝ)*√(q+3*ε) :=
  derivative_at_cutoff he he' (cutoff_pos he hk) (hK.trans (cutoff_cost he hk)) hr hq

theorem minority_coeff {P : ℝ[X]} {K ε q : ℝ}
    (he : 0 < ε) (he' : ε ≤ 1/4) (hk : ε < K)
    (hK : (∑ i ∈ P.support, |P.coeff i|) ≤ K)
    (hr : ∀ x : ℝ, |x| ≤ 1 → -ε ≤ P.eval x ∧ P.eval x ≤ 1+ε)
    (hq : P.eval 0 ≤ q+ε) :
    |P.coeff 1| ≤ 4*(cutoff K ε : ℝ)*√(q+3*ε) := by
  simpa only [← coeff_zero_eq_eval_zero,coeff_derivative,Nat.cast_zero,zero_add,mul_one] using
    minority_derivative he he' hk hK hr hq

#check low_error
#print axioms low_error
#check derivative_at_cutoff
#print axioms derivative_at_cutoff
#check minority_derivative
#print axioms minority_derivative
#check minority_coeff
#print axioms minority_coeff

end
end AffineCoverRank.MinorityDerivative
