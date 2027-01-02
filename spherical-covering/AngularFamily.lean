module

public import AngularBands
public import AngularRootExpansion
public import BernsteinCone

/-! The normalized coordinate change for the angular calibration. The fitted
rows may depend on the parameter; the degree is in V = b S, not in K. -/

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.AngularBands
open Exterior Exterior.Diagonal Real Finset Set
open AngularRoot.Cell.Expansion (speed)

/-- A row family at a fixed dimension. The inputs are the coefficients of
H/b, √K C and B in the rescaled argument, before any rounding in S. -/
structure Family where
  degree : ℕ
  L : ℝ → ℝ
  h : ℝ → ℕ → ℝ
  c : ℝ → ℕ → ℝ
  B : ℝ → ℕ → ℝ

namespace Family
variable (F : Family) {n : ℕ} {K T : ℝ} {R : Band}

def data (n : ℕ) (K : ℝ) : Data where
  degree := F.degree
  L := F.L K
  H k := F.h K k * speed n K ^ (k+1)
  C k := F.c K k * speed n K ^ k / √K
  B k := F.B K k * speed n K ^ k

lemma speed_mul (n : ℕ) (K T : ℝ) : speed n K * T = axis n K T := by
  rw [speed,axis,mul_one,axis]

lemma speed_eq (hr : R.Covers n K) : speed n K = (K-1)/((1-1/(n:ℝ))*√K) := by
  have hn : 0 < (n:ℝ) := by linarith only [hr.bounds.1]
  have hn' : 0 < (n:ℝ)-1 := by linarith only [hr.bounds.1]
  have hk : 0 < √K := sqrt_pos.mpr (by linarith only [hr.bounds.2.1])
  rw [speed,axis,mul_one,regularA,
    show 1-1/(n:ℝ) = ((n:ℝ)-1)/n by rw [sub_div,div_self hn.ne']]
  field_simp

lemma speed_factors (hr : R.Covers n K) :
    speed n K * (√K/n) = (K-1)/((n:ℝ)-1) ∧
    (1-1/(n:ℝ))*√K * speed n K = K-1 := by
  have hn : 0 < (n:ℝ) := by linarith only [hr.bounds.1]
  have hn' : 0 < (n:ℝ)-1 := by linarith only [hr.bounds.1]
  have hk : 0 < √K := sqrt_pos.mpr (by linarith only [hr.bounds.2.1])
  rw [speed,axis,mul_one,regularA]
  constructor <;> field_simp

/-- The whole closed initial rectangle uses the same r chart, including
T = 0. The upper endpoint is that of the uniform62 tables. -/
theorem axis_initial (hr : Band.initial.Covers n K) (ht : T ∈ Icc (0:ℝ) 1) :
    axis n K T ∈ Icc (0:ℝ) 2.33 := by
  have hK : K ≤ 7 := hr.2.2.2
  have h := BernsteinCone.flat_upper (K := K) (Kmax := 7) (R := 1) (t := 1/n)
    (tmax := 1/46) (by linarith only [hr.bounds.2.1]) hK (by norm_num)
    (one_div_le_one_div_of_le (by norm_num) hr.bounds.1) (by norm_num) ht.1 ht.2
  simp only [BernsteinCone.b,mul_one] at h
  refine ⟨(axis_bounds hr ht).1,?_⟩
  rw [← speed_mul,speed_eq hr,show (K-1)/((1-1/(n:ℝ))*√K) = (K-1)/√K/(1-1/(n:ℝ)) by
    simp only [div_eq_mul_inv,mul_inv_rev,mul_assoc]]
  refine h.trans ?_
  have hs : 2.64 ≤ √7 := le_sqrt_of_sq_le (by norm_num)
  rw [div_le_iff₀ (by norm_num),div_le_iff₀ (by positivity)]
  linarith only [hs]

/-- The polynomial identities apply to the support and endpoint tests as
well as the integrands, without restricting the argument to a grid. -/
theorem values (hr : R.Covers n K) (s : ℝ) :
    let p := F.data n K
    let b := speed n K
    value p.degree p.H s = b * value F.degree (F.h K) (b*s) ∧
    √K * value p.degree p.C s = value F.degree (F.c K) (b*s) ∧
    value p.degree p.B s = value F.degree (F.B K) (b*s) := by
  have hk : 0 < √K := sqrt_pos.mpr (by linarith only [hr.bounds.2.1])
  simp only [data,value,mul_sum]
  refine ⟨sum_congr rfl ?_,sum_congr rfl ?_,sum_congr rfl ?_⟩
  · intro k _; rw [pow_succ,mul_pow]; ring
  · intro k _; rw [mul_pow]; field_simp
  intro k _; rw [mul_pow]; ring

/-- The j-th binomial weight in `raw`: a = ξ/(n-1), ξ = K-1. -/
def w (n : ℕ) (K : ℝ) (k j : ℕ) := ((K-1)/((n:ℝ)-1))^j * k.choose j

/-- J(q,k) and Y(k) in the paper. Their K dependence at fixed r is
polynomial, and the x dependence is entirely in the original moments. -/
def J (n : ℕ) (K r x : ℝ) (q k : ℕ) :=
  ∑ j ∈ range (k+1), w n K k j * r^(k-j) * moment n x (k+q) j

def Y (n : ℕ) (K r x : ℝ) (k : ℕ) :=
  ∑ j ∈ range (k+1), w n K k j * r^(k-j) * moment n x (k+1) (j+1)

def rawU (n : ℕ) (K r x : ℝ) :=
  F.L K * angularG₀ n x - angularM n x + ∑ k ∈ range (F.degree+1),
    ((K-1)*F.h K k*Y n K r x k + (r*(F.c K k-F.h K k)-x*F.c K k)*J n K r x 1 k)

def rawV (n : ℕ) (K r x : ℝ) :=
  ∑ k ∈ range (F.degree+1), (F.c K k*Y n K r x k - F.B K k*J n K r x 0 k +
    theta*(x-r)*F.c K k*J n K r x 1 k)

/-- Powers `k-j+1` and `k-j` contribute to two different rows. The x
multiplication is external to the moment, as in `mulx` in the checker. -/
theorem rawU_eq_sum (n : ℕ) (K r x : ℝ) :
    F.rawU n K r x = F.L K * angularG₀ n x - angularM n x +
      ∑ k ∈ range (F.degree+1), ∑ j ∈ range (k+1),
        let u := w n K k j * F.h K k
        let v := w n K k j * F.c K k
        let m := moment n x (k+1) j
        r^(k-j+1)*((v-u)*m) + r^(k-j)*(u*(K-1)*moment n x (k+1) (j+1)-v*(x*m)) := by
  unfold rawU
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [Y,J,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [pow_succ]
  ring

theorem rawV_eq_sum (n : ℕ) (K r x : ℝ) :
    F.rawV n K r x = ∑ k ∈ range (F.degree+1), ∑ j ∈ range (k+1),
      let v := w n K k j * F.c K k
      let m := moment n x (k+1) j
      r^(k-j+1)*(-v*theta*m) + r^(k-j)*(v*moment n x (k+1) (j+1) -
        w n K k j * F.B K k * moment n x k j + v*theta*(x*m)) := by
  unfold rawV
  refine sum_congr rfl fun k _ => ?_
  rw [Y,J,J,mul_sum,mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [pow_succ,Nat.add_zero]
  ring

private lemma mixed_scaled (hr : R.Covers n K) (T x : ℝ) (k a b : ℕ) :
    speed n K ^ k * mixed n K T x k a b = ∑ j ∈ range (k+1),
      w n K k j * (axis n K T)^(k-j) * moment n x (k+a+b) (j+b) := by
  rw [mixed,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have h : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [w,← (speed_factors hr).1,← speed_mul,mul_pow,mul_pow,
    show speed n K ^ k = speed n K ^ (k-j) * speed n K ^ j by rw [← pow_add,Nat.sub_add_cancel h]]
  ring

private lemma expand_scaled (hr : R.Covers n K) (T x : ℝ) (d a b : ℕ)
    (f g : ℕ → ℝ) (s t : ℝ) (he : ∀ k, s*g k = t*f k*speed n K^k) :
    s*expansion n K T x d g a b = t*∑ k ∈ range (d+1), f k*∑ j ∈ range (k+1),
      w n K k j*(axis n K T)^(k-j)*moment n x (k+a+b) (j+b) := by
  rw [expansion,mul_sum,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_assoc,he,mul_assoc _ (speed n K ^ k),mixed_scaled hr,mul_assoc]

private lemma H_scaled (hr : R.Covers n K) (T x : ℝ) (a b : ℕ) :
    expansion n K T x (F.data n K).degree (F.data n K).H a b =
      speed n K*∑ k ∈ range (F.degree+1), F.h K k*∑ j ∈ range (k+1),
        w n K k j*(axis n K T)^(k-j)*moment n x (k+a+b) (j+b) := by
  simpa only [data,one_mul] using expand_scaled hr T x F.degree a b (F.h K) (F.data n K).H
    1 (speed n K) (by intro k; dsimp only [data]; rw [pow_succ]; ring)

private lemma C_scaled (hr : R.Covers n K) (T x : ℝ) (a b : ℕ) :
    √K*expansion n K T x (F.data n K).degree (F.data n K).C a b =
      ∑ k ∈ range (F.degree+1), F.c K k*∑ j ∈ range (k+1),
        w n K k j*(axis n K T)^(k-j)*moment n x (k+a+b) (j+b) := by
  have hk : 0 < √K := sqrt_pos.mpr (by linarith only [hr.bounds.2.1])
  simpa only [data,one_mul] using expand_scaled hr T x F.degree a b (F.c K) (F.data n K).C
    (√K) 1 (by intro k; dsimp only [data]; rw [mul_div_cancel₀ _ hk.ne',one_mul])

private lemma B_scaled (hr : R.Covers n K) (T x : ℝ) :
    expansion n K T x (F.data n K).degree (F.data n K).B 0 0 =
      ∑ k ∈ range (F.degree+1), F.B K k * J n K (axis n K T) x 0 k := by
  simpa only [data,one_mul,J,Nat.add_zero] using expand_scaled hr T x F.degree 0 0 (F.B K)
    (F.data n K).B 1 1 (by intro k; dsimp only [data]; rw [one_mul,one_mul])

/-- Unnormalized price numerator in the common r chart, including x = r. -/
theorem U_eq_raw (hr : R.Covers n K) (T x : ℝ) :
    (F.data n K).U n K T x = F.rawU n K (axis n K T) x := by
  have hk : 0 < √K := sqrt_pos.mpr (by linarith only [hr.bounds.2.1])
  have hv : √K*x-n*regularA n K*T = (x-axis n K T)*√K := by
    rw [axis]; field_simp
  rw [Data.U,numerator,Diagonal.correction,hv,mul_assoc (x-axis n K T),F.C_scaled hr,
    F.H_scaled hr,F.H_scaled hr,← mul_assoc T,mul_comm T,speed_mul,
    ← mul_assoc ((1-1/(n:ℝ))*√K),(speed_factors hr).2]
  simp only [rawU,J,Y,data,Nat.add_zero,sub_mul,mul_sub,mul_assoc,mul_sum,sum_add_distrib,
    sum_sub_distrib]
  ring

/-- Unnormalized balance numerator, with the external x-r factor intact. -/
theorem V_eq_raw (hr : R.Covers n K) (T x : ℝ) :
    (F.data n K).V n K T x = F.rawV n K (axis n K T) x := by
  have hv : rayV n K T x = (x-axis n K T)*√K := mul_comm _ _
  rw [Data.V,third,F.C_scaled hr,F.B_scaled hr,hv,← mul_assoc theta,
    mul_assoc (theta*(x-axis n K T)),F.C_scaled hr]
  simp only [rawV,J,Y,Nat.add_zero,mul_assoc,mul_sum,sum_add_distrib,sum_sub_distrib]

/-- The three diagonal residuals use the same two sums; `ux` differentiates
in x with r fixed, before restricting to x = r. -/
theorem diagonal (hr : R.Covers n K) (ht : T ∈ Icc (0:ℝ) 1) :
    let p := F.data n K
    let r := axis n K T
    p.u n K T = F.rawU n K r r ∧ p.ux n K T = deriv (F.rawU n K r) r ∧
      p.v n K T = F.rawV n K r r := by
  refine ⟨F.U_eq_raw hr T _,?_,F.V_eq_raw hr T _⟩
  rw [← funext (F.U_eq_raw hr T)]
  exact ((F.data n K).partial_deriv hr ht).deriv.symm

end Family
end SphericalCovering.AngularLoss.AngularBands
