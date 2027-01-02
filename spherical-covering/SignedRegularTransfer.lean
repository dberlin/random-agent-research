module

public import SignedTiltNormalizer
public import SignedTiltDensity
public import SignedRegularShape
public import SignedProductCube
public import SignedRegularRadial

@[expose] public section
noncomputable section
namespace SphericalCovering.SignedProductMoments
open MeasureTheory Real Finset SignedRegularCone SignedRegularMoments SignedRegularShape AngularLoss
open ChartGaussian.Dirichlet
open scoped Classical

variable {p : ℕ} {K m : ℝ}
local notation "S₀" => S p K m
local notation "w₀" => w p K
local notation "τ₀" => τ K m
local notation "Z₀" => normalizer p K m
local notation "D₀" => regularD (p+1:ℕ) K
local notation "I" => Set.Icc (1:ℝ) (p:ℝ)
local notation "J" => Set.Ioi (0:ℝ)
local notation "ρ" => SphericalCovering.density (form p K)
local notation "π₀" => joint p K m
local notation "μ" => trueLaw p K
local notation "E₀" => product p K m
local notation "E" => expect p K
local notation "f₀" => field p K m

private def radius (p : ℕ) (K m v : ℝ) := √((w p K + S p K m)/(w p K + v))
private def avg {p : ℕ} (m : ℝ) (b : Vec p) := (∑ i, X m (b i))/p
private def kernel (p : ℕ) (r : ℝ) := r^(p-1)*exp (-(1/2)*r^2)

/- A nonnegative integral of a difference suffices for the angular comparison.
If the difference were not integrable on an exceptional ray, its Bochner
integral would vanish; no pointwise radial integrability assumption is needed. -/
private lemma kernel_sub {g : ℝ → ℝ} {c : ℝ}
    (h : c ≤ (∫ r in J, kernel p r * g r) / radialConstant p) :
    0 ≤ ∫ r in J, kernel p r * (g r-c) := by
  have hk : IntegrableOn (kernel p) J := by
    have hp := radialConstant_pos p
    by_contra hn
    exact hp.ne' (integral_undef hn)
  have hc := hk.mul_const c
  simp_rw [mul_sub]
  by_cases hi : IntegrableOn (fun r => kernel p r*g r - kernel p r*c) J
  · have hg : IntegrableOn (fun r => kernel p r*g r) J := by
      exact (hi.add hc).congr_fun (fun r _ => sub_add_cancel _ _) measurableSet_Ioi
    rw [integral_sub hg hc,integral_mul_const,sub_nonneg,mul_comm]
    exact (le_div_iff₀ (radialConstant_pos p)).mp h
  exact (integral_undef hi).symm.le

namespace Law
variable (a : Law p K m)
include a

private lemma dim_pos : 0 < p := by exact_mod_cast a.hp

private lemma shift_avg (b : Vec p) : shift m b = avg m b - 1 := by
  simp only [shift,U,avg,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one,sub_div,div_self a.hp.ne']

private lemma radius_pos {v : ℝ} (hv : v ∈ I) : 0 < radius p K m v :=
  sqrt_pos.mpr (div_pos (add_pos a.w_pos (a.M_pos _)) (add_pos a.w_pos (zero_lt_one.trans_le hv.1)))

private lemma scale_form {z : Vec p} (hz : total z = 1) (hv : V z ∈ I) :
    (radius p K m (V z)/√(p:ℝ)*(p*m))^2 * form p K z = 1 := by
  have hp := a.hp
  have hd := a.hd
  have hw := a.w_pos
  have hs : 0 < S₀ := a.M_pos 2
  have hv' := zero_lt_one.trans_le hv.1
  have he : D₀*m^2*(w₀+S₀) = 1 := by
    have h := a.recurrence 0
    norm_num only [Nat.cast_zero,zero_add,a.M_zero,a.M_one,one_mul,mul_one] at h
    rw [mul_add,show D₀*m^2*w₀ = τ₀ by unfold τ w; field_simp]
    exact h.symm
  have hq : form p K z = D₀*(w₀+V z)/p := by
    change ∑ i, z i = 1 at hz
    rw [form_eq,V,hz,one_pow,div_one,show regularA (p+1:ℕ) K = (K-1)/p by
      rw [regularA,Nat.cast_add,Nat.cast_one,add_sub_cancel_right],w]
    field_simp
    ring
  rw [hq,mul_pow,div_pow,radius,sq_sqrt (by positivity),sq_sqrt hp.le]
  field_simp
  linarith only [he]

/- On a fixed ray the true Gaussian radius is chi-distributed. Scaling the
sum of the coordinates to this radius gives the factor R/√p in (sig:radial). -/
private lemma ray_nonneg (g : Vec p → ℝ) (W : ℝ → ℝ → ℝ)
    (hcone : ∀ b ∈ positiveCone p, g b = W (V b) (avg m b))
    (hχ : ∀ v ∈ I, 0 ≤ ∫ r in J, kernel p r * W v (radius p K m v*(r/√(p:ℝ))))
    {z : Vec p} (hz : total z = 1) (hpos : z ∈ positiveCone p) :
    0 ≤ ∫ s in J, s^(p-1) * (g (s • z) * ρ (s • z)) := by
  have hv : V z ∈ I := V_bounds _ hpos a.dim_pos
  let c := radius p K m (V z)/√(p:ℝ)*(p*m)
  have hp := a.hp
  have hm := a.pos
  have hc : 0 < c := by have := a.radius_pos hv; unfold c; positivity
  have hq : c^2 * form p K z = 1 := a.scale_form hz hv
  have he (r : ℝ) (hr : r ∈ J) : (c*r)^(p-1) * (g ((c*r) • z) * ρ ((c*r) • z)) =
      c^(p-1) * (kernel p r * W (V z) (radius p K m (V z)*(r/√(p:ℝ)))) := by
    have hcr := mul_pos hc hr.out
    have hx : (c*r) • z ∈ positiveCone p := fun i => mul_pos hcr (hpos i)
    have hmean : avg m ((c*r) • z) = radius p K m (V z)*(r/√(p:ℝ)) := by
      change ∑ i, z i = 1 at hz
      simp only [avg,X,Pi.smul_apply,smul_eq_mul,← sum_div,← mul_sum,hz,mul_one]
      unfold c
      field_simp
    have hh : form p K ((c*r) • z) = r^2 := by
      rw [show form p K ((c*r) • z) = (c*r)^2 * form p K z from gramQuadratic_smul _ _ _ _ _,
        mul_pow,mul_right_comm,hq,one_mul]
    rw [hcone _ hx,hmean,V_scale _ hcr,SphericalCovering.density,hh,kernel,mul_pow,
      show -(1/2)*r^2 = -r^2/2 by ring]
    ring
  have hh := integral_comp_mul_left_Ioi (fun s => s^(p-1)*(g (s • z)*ρ (s • z))) 0 hc
  rw [mul_zero,smul_eq_mul,setIntegral_congr_fun measurableSet_Ioi he,integral_const_mul] at hh
  apply nonneg_of_mul_nonneg_right _ (inv_pos.mpr hc)
  rw [← hh]
  exact mul_nonneg (pow_nonneg hc.le _) (hχ _ hv)

private lemma polar_nonneg (g : Vec p → ℝ) (W : ℝ → ℝ → ℝ)
    (hcone : ∀ b ∈ positiveCone p, g b = W (V b) (avg m b))
    (hχ : ∀ v ∈ I, 0 ≤ ∫ r in J, kernel p r * W v (radius p K m v*(r/√(p:ℝ)))) :
    0 ≤ ∫ b, g b ∂μ := by
  have hd : Measurable ρ := by
    unfold SphericalCovering.density
    simp_rw [form_eq]
    fun_prop
  have hm := a.mass_pos
  rw [trueLaw,integral_withDensity_eq_integral_toReal_smul
    (hd.div_const (SignedRegularCone.mass p K)).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have ht (b : Vec p) : (ENNReal.ofReal (ρ b / SignedRegularCone.mass p K)).toReal • g b =
      g b * ρ b / SignedRegularCone.mass p K := by
    have hb : 0 ≤ ρ b := (exp_pos _).le
    rw [ENNReal.toReal_ofReal (div_nonneg hb hm.le),smul_eq_mul,mul_comm,mul_div_assoc]
  simp_rw [ht]
  rw [integral_div]
  apply div_nonneg _ hm.le
  by_cases hi : IntegrableOn (fun b => g b * ρ b) (positiveCone p)
  · rw [disintegrate a.dim_pos hi,angular]
    apply integral_nonneg
    intro z
    dsimp only
    split
    · next hz =>
      have h₀ := total_pos a.dim_pos hz
      exact mul_nonneg (by positivity) (a.ray_nonneg g W hcone hχ (simplex_total a.dim_pos hz)
        (fun i => mul_pos (inv_pos.mpr h₀) (hz i)))
    exact le_rfl
  exact (integral_undef hi).symm.le

private lemma int_direction {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun b : Vec p => f (V b)) μ := by
  have := a.true_probability
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image (hf.abs.continuousOn (s := I))
  have hv : Measurable (@V p) := by unfold V; fun_prop
  apply (integrable_const M).mono' (hf.measurable.comp hv).aestronglyMeasurable
  filter_upwards [trueLaw_cone p K] with b hb
  exact hM ⟨V b,V_bounds _ hb a.dim_pos,rfl⟩

private lemma transfer {F : Vec p → ℝ} {f : ℝ → ℝ} {c : ℝ} (G : ℝ → ℝ → ℝ)
    (hF : Integrable F π₀) (hf : Continuous f)
    (hcone : ∀ b ∈ positiveCone p, F b = G (V b) (avg m b))
    (hχ : ∀ v ∈ I, c*f v ≤ (∫ r in J, kernel p r *
      (let x := radius p K m v*(r/√(p:ℝ)); G v x * exp (p*τ₀*(x-1)^2/2))) / radialConstant p) :
    c*E f ≤ E₀ F / Z₀ := by
  let T := fun b : Vec p => F b * exp (p*τ₀*shift m b^2/2)
  have ht (b : Vec p) : T b * ratio p K m b = F b / Z₀ := by
    unfold T ratio
    rw [← mul_div_assoc,mul_assoc,← exp_add,show p*τ₀*shift m b^2/2 +
        -(p*τ₀*shift m b^2)/2 = 0 by ring,exp_zero,mul_one]
  have hi : Integrable T μ := by
    rw [a.true_integrable_iff]
    simp_rw [ht]
    exact hF.div_const _
  have he : (∫ b, T b ∂μ) = E₀ F / Z₀ := by
    rw [a.true_integral,a.product_eq]
    simp_rw [ht,integral_div]
  have hu := a.polar_nonneg (fun b => T b - c*f (V b))
    (fun v x => G v x * exp (p*τ₀*(x-1)^2/2) - c*f v)
    (fun b hb => by unfold T; rw [hcone b hb,a.shift_avg])
    (fun v hv => kernel_sub (g := fun r =>
      let x := radius p K m v*(r/√(p:ℝ)); G v x * exp (p*τ₀*(x-1)^2/2)) (hχ v hv))
  rw [integral_sub hi ((a.int_direction hf).const_mul _),he,integral_const_mul,
    ← a.expect_eq,sub_nonneg] at hu
  exact hu

private lemma strict_transfer {F : Vec p → ℝ} {f : ℝ → ℝ} {d C P : ℝ} (G : ℝ → ℝ → ℝ)
    (hF : Integrable F π₀) (hf : Continuous f)
    (hcone : ∀ b ∈ positiveCone p, F b = G (V b) (avg m b))
    (hχ : ∀ v ∈ I, exp (-d/p)/√(1-τ₀/2)*f v ≤ (∫ r in J, kernel p r *
      (let x := radius p K m v*(r/√(p:ℝ)); G v x * exp (p*τ₀*(x-1)^2/2))) / radialConstant p)
    (hP : (p:ℝ)*E₀ F ≤ P) (hC : 0 ≤ C)
    (hc : P < (p:ℝ)*((1/√(1+τ₀*(S₀-1))-2.25/p)/√(1-τ₀/2))*exp (-d/p)*C) :
    E f < C := by
  by_contra! hh
  have ht := (le_div_iff₀ (normalizer_pos a.toRange a.pos)).mp (a.transfer G hF hf hcone hχ)
  apply (not_lt_of_ge (le_trans _ hP)) hc
  calc
    _ ≤ (p:ℝ)*(Z₀/√(1-τ₀/2))*exp (-d/p)*C := by
      gcongr
      exact a.normalizer_lower
    _ = (p:ℝ)*(exp (-d/p)/√(1-τ₀/2)*C*Z₀) := by ring
    _ ≤ (p:ℝ)*E₀ F := by
      apply mul_le_mul_of_nonneg_left _ a.hp.le
      exact le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hh (by positivity)) (normalizer_pos a.toRange a.pos).le) ht

omit a in
private lemma scale_kernel {d k : ℝ} {g : ℝ → ℝ} (hk : 0 ≤ k)
    (h : d ≤ (∫ r in J, kernel p r*g r)/radialConstant p) :
    k*d ≤ (∫ r in J, kernel p r*(k*g r))/radialConstant p := by
  simp_rw [mul_left_comm (kernel p _) k,integral_const_mul,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h hk

private lemma weighted_observable {A B : ℝ} {b : Vec p} (hb : b ∈ positiveCone p) :
    obs S₀ m 2 b - A*obs S₀ m 3 b + B*obs S₀ m 4 b =
      (V b-S₀)^2 * ((avg m b)^4*(1-2*(avg m b-1))^2 *
      (1-A*((V b-S₀)*(avg m b)^2)+B*((V b-S₀)*(avg m b)^2)^2)) := by
  simp only [obs,a.gap_eq b hb,a.shift_avg,avg]
  ring

private lemma cube_observable {b : Vec p} (hb : b ∈ positiveCone p) :
    max (-gap S₀ m b) 0 ^ 3 = leftCube S₀ (V b) * (avg m b)^6 := by
  have h := max_mul_of_nonneg (S₀-V b) 0 (sq_nonneg (avg m b))
  rw [zero_mul] at h
  rw [a.gap_eq b hb,← neg_mul,neg_sub,leftCube]
  change max ((S₀-V b)*(avg m b)^2) 0 ^ 3 = _
  rw [← h,mul_pow,← pow_mul]

private lemma weighted_cost {A B c C : ℝ} (hp : 199 ≤ (p:ℝ)) (hw : 5 ≤ w₀)
    (hab : SignedRegularRadial.Allowed A B c) (hC : 0 ≤ C)
    (hc : f₀ 2 0 + (1/p)*diff (1/p) S₀ f₀ +
      (B*raised (1/p) S₀ f₀ 4 - A*raised (1/p) S₀ f₀ 3)/p <
      (p:ℝ)*((1/√(1+τ₀*(S₀-1))-2.25/p)/√(1-τ₀/2))*exp (-(12+c)/p)*C) :
    E (weightedSquare S₀ A B) < C := by
  let F := fun b : Vec p => obs S₀ m 2 b - A*obs S₀ m 3 b + B*obs S₀ m 4 b
  have hi : Integrable F π₀ := ((a.obs_integrable 2).sub' ((a.obs_integrable 3).const_mul A)).add
    ((a.obs_integrable 4).const_mul B)
  refine a.strict_transfer (d := 12+c) (fun v x => (v-S₀)^2 *
    (x^4*(1-2*(x-1))^2*SignedRegularRadial.poly A B ((v-S₀)*x^2)))
    hi (weightedSquare_cont _ _ _) (fun _ hb => a.weighted_observable hb) ?_ ?_ hC hc
  · intro v hv
    have h := SignedRegularRadial.radial hp hw a.S_bounds hv hab
    dsimp only [SignedRegularRadial.chi] at h
    rw [← a.tau_eq] at h
    have hmul := scale_kernel (p := p) (g := fun r =>
      let x := radius p K m v*(r/√(p:ℝ))
      x^4*(1-2*(x-1))^2*SignedRegularRadial.poly A B ((v-S₀)*x^2)*exp (p*τ₀*(x-1)^2/2))
      (sq_nonneg (v-S₀)) h
    refine le_trans (le_of_eq ?_) (hmul.trans_eq ?_)
    · unfold weightedSquare SignedRegularRadial.minimum SignedRegularRadial.poly
      ring
    · simp only [mul_assoc]
  have hp₅ : 5 ≤ p := by exact_mod_cast (show (5:ℝ) ≤ p by linarith)
  unfold F
  rw [a.weighted_eq hp₅]
  exact le_of_eq (by ring)

/-- Strict square budget for both A and B. The constant polynomial has radial cost 12. -/
theorem square_lt {C : ℝ} (hp : 199 ≤ (p:ℝ)) (hw : 5 ≤ w₀) (hC : 0 ≤ C)
    (hc : f₀ 2 0 + (1/p)*diff (1/p) S₀ f₀ <
      (p:ℝ)*((1/√(1+τ₀*(S₀-1))-2.25/p)/√(1-τ₀/2))*exp (-12/p)*C) :
    E (sq S₀) < C := by
  have h := a.weighted_cost (A := 0) (B := 0) (c := 0) hp hw (Or.inl ⟨rfl,rfl,rfl⟩)
    hC (by simpa only [zero_mul,sub_zero,zero_div,add_zero] using hc)
  have hs : weightedSquare S₀ 0 0 = SignedRegularMoments.sq S₀ := by
    funext v
    simp [weightedSquare,SignedRegularMoments.sq]
  rwa [hs] at h

/-- Quadratic weighted budget in B, retaining the signed cubic term. -/
theorem weighted_lt {A B C : ℝ} (hp : 199 ≤ (p:ℝ)) (hw : 5 ≤ w₀)
    (hab : SignedRegularRadial.Allowed A B 3) (hC : 0 ≤ C)
    (hc : f₀ 2 0 + (1/p)*diff (1/p) S₀ f₀ +
      (B*raised (1/p) S₀ f₀ 4 - A*raised (1/p) S₀ f₀ 3)/p <
      (p:ℝ)*((1/√(1+τ₀*(S₀-1))-2.25/p)/√(1-τ₀/2))*exp (-15/p)*C) :
    E (weightedSquare S₀ A B) < C :=
  a.weighted_cost hp hw hab hC (by rw [show (12:ℝ)+3 = 15 by norm_num]; exact hc)

/-- The sixth-power radial estimate controls just the negative part of the cubic. -/
theorem cube_lt {C m₂ : ℝ} (hp : 399 ≤ (p:ℝ)) (hw : 5 ≤ w₀)
    (h₂ : f₀ 2 0 ≤ m₂) (h₃ : 0 ≤ f₀ 3 0) (h₄ : f₀ 4 0 ≤ 6500) (hC : 0 ≤ C)
    (hc : ((√(m₂*(3*m₂^2+6500/399))/2)^((1:ℝ)/3)+2*(16:ℝ)^((1:ℝ)/3)/√399)^3/√399 <
      (p:ℝ)*((1/√(1+τ₀*(S₀-1))-2.25/p)/√(1-τ₀/2))*exp (-49/p)*C) :
    E (leftCube S₀) < C := by
  have hP := a.cube_le (by exact_mod_cast hp) h₂ h₃ h₄
  refine a.strict_transfer (d := 49) (fun v x => leftCube S₀ v*x^6) a.cube_integrable
    (by unfold leftCube; fun_prop) (fun _ hb => a.cube_observable hb) ?_ hP hC hc
  intro v hv
  have h := SignedRegularRadial.radial_cube hp hw a.S_bounds hv
  dsimp only [SignedRegularRadial.chi] at h
  rw [← a.tau_eq] at h
  have hmul := scale_kernel (p := p) (g := fun r =>
    let x := radius p K m v*(r/√(p:ℝ))
    x^6*exp (p*τ₀*(x-1)^2/2)) (show 0 ≤ leftCube S₀ v by unfold leftCube; positivity) h
  rw [mul_comm _ (leftCube S₀ v)]
  refine hmul.trans_eq ?_
  simp only [mul_assoc]

end Law
end SphericalCovering.SignedProductMoments
