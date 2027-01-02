module

public import ExteriorConeRight
public import ExteriorRootTable

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone
open Real SignedTangent Axis ConeTransfer

variable {s : Strip} {n : ℕ} {K c t : ℝ}

/-- At the root the mass in the center formula cancels, leaving just the
retained logarithmic rate in the squared upper bound for beta. -/
theorem beta_upper (hs : s.Covers n K) (ht : t ∈ band n) (ht₀ : 0 < t)
    (he : SignedTangent.H n t = K * SignedTangent.L n t) (hf : tangentValue n c t ≤ 1.01)
    (hpoly : let q := logRate n n t
      (1.01:ℝ)^2 * Roots.d n t q^3 ≤ (rightRow s).betaMax^2 * Roots.b n t q *
        ((n:ℝ)-t*Roots.d n t q)^2) :
    tangentBeta n K c t ≤ (rightRow s).betaMax := by
  let d := Roots.d n t (logRate n n t)
  let b := Roots.b n t (logRate n n t)
  have hn : 3 < (n:ℝ) := by linarith [hs.1]
  have hp : 0 < (n:ℝ) := by linarith
  have hm : 2 < (n:ℝ) := by linarith
  have hk := zero_lt_one.trans hs.2.1
  have hj := J_pos hp hm ht
  have hq := q_pos hp hm ht
  have hν : 0 < angularN n t := by rw [retained_eq hn ht]; exact div_pos hq hj
  have hflux : b*angularN n t = n := by
    rw [show b = (n:ℝ)*t+rad n t*logRate n n t by unfold b Roots.b Roots.d; ring,
      logRate_flux hp hm ht,retained_eq hn ht,SignedTangent.R]
    field_simp
  obtain ⟨hr,_,hD,_,_,hβ⟩ := tangent_center_formulas hn hk ht ht₀ he c
  change 0 < centerD n K t at hD
  rw [mul_assoc (tangentValue n c t)] at hβ
  change _ = tangentValue n c t * centerM n t / (√K * centerD n K t) at hβ
  have hM : 0 < centerM n t := mul_pos
    (sub_pos.mpr ((div_lt_one hp).mpr (by linarith))) (mass_pos_ray hn ht)
  have hkd : K*d*angularN n t = n := by
    have hr' : K*((n:ℝ)-1)*t*angularN n t = (K-1)*n := by
      field_simp at hr
      linarith only [hr]
    change (((n:ℝ)-1)*t+d)*angularN n t = n at hflux
    linarith only [hr',congrArg (K*·) hflux]
  have hd := pos_of_mul_pos_right (pos_of_mul_pos_left (hkd.symm ▸ hp : 0 < K*d*angularN n t)
    hν.le) hk.le
  have hcenter : centerD n K t*d = centerM n t*((n:ℝ)-t*d) := by
    have hh : centerD n K t = centerM n t*(K*angularN n t-t) := by
      unfold centerD centerQ centerB centerM
      linarith only [hr]
    rw [hh,mul_assoc,sub_mul,mul_right_comm K _ d,hkd]
  change (1.01:ℝ)^2*d^3 ≤ (rightRow s).betaMax^2*b*((n:ℝ)-t*d)^2 at hpoly
  rw [← mul_right_cancel₀ hν.ne' (hkd.trans hflux.symm)] at hpoly
  have hmax : 0 ≤ (rightRow s).betaMax := by cases s <;> norm_num [rightRow]
  rw [hβ,div_le_iff₀ (mul_pos (sqrt_pos.mpr hk) hD)]
  refine (mul_le_mul_of_nonneg_right hf hM.le).trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow (rightRow s).betaMax,mul_pow (√K),sq_sqrt hk.le]
  apply le_of_mul_le_mul_right _ (pow_pos hd 3)
  calc
    _ = (1.01:ℝ)^2*d^3*centerM n t^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hpoly (sq_nonneg (centerM n t))
    _ = (rightRow s).betaMax^2*K*d*(centerM n t*((n:ℝ)-t*d))^2 := by ring
    _ = _ := by rw [← hcenter]; ring

end SphericalCovering.AngularLoss.Exterior.C16.Cone
