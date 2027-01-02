module

public import AngularCone
public import AngularCenter
public import AngularMoments
public import AngularObservable
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section

namespace SphericalCovering.AngularLoss.Exterior

open Finset Real MeasureTheory Filter Topology ConeTransfer
noncomputable section

variable {n : ℕ} {K : ℝ} {D : Operator (Fin n)}

local notation "V" => Fin n → ℝ
local notation "d" => regularD n K
local notation "a" => regularA n K
local notation "G" => gram D d a
local notation "Q" => gramQuadratic D d a
local notation "ρ" => density G K
local notation "μ" => tilted ρ
local notation "R" => radialFactor D d a K
local notation "S" => angularS D d a K
local notation "W" => angularW D d a K
local notation "m" => angularMean D d a K
local notation "T" => exitT D d a K

variable (g : Geometry D K)
include g

private theorem dim : 0 < (n:ℝ) := by linarith [g.dim]

private theorem law : Law ρ D (energy G K D) :=
  density_law g.signed (gram_continuous _ _ _) g.pos (by simpa using dim g) _

private theorem expect (f : V → ℝ) : (∫ w, f w ∂μ) = ∫ w, f w * ρ w ∂orthant (Fin n) := by
  have h := law g
  rw [tilted, integral_withDensity_eq_integral_toReal_smul h.cont.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (h.pos _).le, smul_eq_mul, mul_comm]

private theorem prob : IsProbabilityMeasure μ := by
  apply isProbabilityMeasure_iff_real.mpr
  simpa [integral_const, (law g).prob] using expect g (fun _ => 1)

private theorem integ (f : V → ℝ) :
    Integrable f μ ↔ Integrable (fun w => f w * ρ w) (orthant (Fin n)) := by
  have h := law g
  rw [tilted, integrable_withDensity_iff h.cont.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (h.pos _).le]

omit g in
private theorem ae_pos : ∀ᵐ w ∂μ, 0 ≤ w :=
  (show ∀ᵐ w ∂orthant (Fin n), 0 ≤ w from ae_restrict_mem measurableSet_Ici).filter_mono
    (withDensity_absolutelyContinuous _ _).ae_le

omit g in
private def boost (t x c : ℝ) := (x-t*c/2)^2 * max (1-2*|t*(x-t*c/2)|) 0 - c

omit g in
private theorem boost_le {t x c M : ℝ} (ht : |t| ≤ 1) (hc : |c| ≤ M) :
    |boost t x c| ≤ (|x|+M)^2 + M := by
  have hp := (abs_nonneg c).trans hc
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (le_max_right _ _))]
  apply add_le_add _ hc
  refine (mul_le_of_le_one_right (sq_nonneg _) (max_le (by linarith [abs_nonneg (t*(x-t*c/2))]) zero_le_one)).trans ?_
  rw [← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  apply (abs_sub _ _).trans
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [mul_le_mul ht hc (abs_nonneg _) zero_le_one]

omit g in
private theorem boost_exp (t x c : ℝ) :
    1 + t*x + t^2/2 * boost t x c ≤ exp (t*x-t^2/2*c) := by
  let u := t*(x-t*c/2)
  have e : t*x-t^2/2*c = u := by unfold u; ring
  rw [e, boost, show t*(x-t*c/2) = u from rfl]
  rcases le_total 0 (1-2*|u|) with h|h
  · rw [max_eq_left h]
    have hh := (abs_le.mp (Real.exp_bound (by linarith : |u| ≤ 1) (n := 3) (by decide))).1
    norm_num [sum_range_succ, Nat.factorial] at hh
    have e' : 1+t*x+t^2/2*((x-t*c/2)^2 * (1-2*|u|)-c) = 1+u+u^2/2-|u|^3 := by
      rw [pow_succ |u| 2, sq_abs]
      unfold u; ring
    rw [e']; linarith only [hh, pow_nonneg (abs_nonneg u) 3]
  · rw [max_eq_right h]; linarith only [Real.add_one_le_exp u,e]

private theorem log_gain (x y : V) :
    2*log (ρ ((1-(1/2:ℝ)) • x + (1/2:ℝ) • y)) = log (ρ x) + log (ρ y) + Q (x-y)/(4*K) := by
  have he (z : V) : log (ρ z) = -Q z/(2*K)-log (mass G K) := by
    rw [density, weight, log_div (exp_pos _).ne' (mass_pos g.signed (gram_continuous _ _ _)
      g.pos (by simpa using dim g)).ne', log_exp]; rfl
  have h (z v : V) : Q (z+v) + Q (z-v) = 2*(Q z + Q v) := by
    unfold gramQuadratic
    rw [← sum_add_distrib, ← sum_add_distrib, Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [gram, map_add, map_sub, Pi.add_apply, Pi.sub_apply, sum_add_distrib, sum_sub_distrib]
    ring
  simp only [he, show 1-(1/2:ℝ) = 1/2 by norm_num, ← smul_add, gramQuadratic_smul]
  have := g.pos
  field_simp; linarith only [h x y]

/-- The perturbation includes the quadratic Taylor coefficient but is
bounded by the exponential. No exponential moments of the statistic are
required. -/
private theorem test {F C : V → ℝ} (hf : Continuous F) (hc : Continuous C)
    (hi : Integrable F μ) (hm : (∫ w, F w ∂μ) = 0)
    (t : ℝ) (hb : Integrable (fun w => boost t (F w) (C w)) μ)
    (hp : 0 < t^2/2 * ∫ w, boost t (F w) (C w) ∂μ) :
    ∃ f : V → ℝ, Continuous f ∧ (∀ w, 0 < f w) ∧ Integrable f (orthant (Fin n)) ∧
      1 < (∫ w, f w ∂orthant (Fin n)) ∧ ∀ w, log (f w) ≤ log (ρ w) + t*F w - t^2/2*C w := by
  have := prob g
  let A := fun w => t*F w-t^2/2*C w
  let H := fun w => 1 + t*F w + t^2/2 * boost t (F w) (C w)
  let f := fun w => max (exp (min 0 (A w))) (H w)
  have hiH : Integrable H μ := ((integrable_const _).add (hi.const_mul _)).add (hb.const_mul _)
  have hi' : Integrable (fun w => exp (min 0 (A w))) μ := Integrable.of_bound
    (Continuous.aestronglyMeasurable (by unfold A; fun_prop)) 1
    (Eventually.of_forall fun w => by rw [Real.norm_of_nonneg (exp_pos _).le]; exact exp_le_one_iff.mpr (min_le_left _ _))
  have hp' (w) : 0 < f w := (exp_pos _).trans_le (le_max_left _ _)
  have hiF : Integrable f μ := hi'.sup hiH
  refine ⟨fun w => f w * ρ w, (show Continuous f by unfold f A H boost; fun_prop).mul (law g).cont,
    fun w => mul_pos (hp' w) ((law g).pos w), (integ g _).mp hiF, ?_, ?_⟩
  · rw [← expect g]
    refine lt_of_lt_of_le ?_ (integral_mono hiH hiF fun _ => le_max_right _ _)
    unfold H
    have ht : Integrable (fun w => 1+t*F w) μ := (integrable_const _).add (hi.const_mul t)
    rw [integral_add ht (hb.const_mul _),
      integral_add (integrable_const _) (hi.const_mul t), integral_const, integral_const_mul,
      integral_const_mul, hm, probReal_univ, one_smul]
    linarith
  · intro w
    rw [log_mul (hp' w).ne' ((law g).pos _).ne']
    have h : f w ≤ exp (A w) := max_le (exp_le_exp.mpr (min_le_right _ _)) (boost_exp _ _ _)
    have hl := (log_le_iff_le_exp (hp' w)).mpr h
    unfold A at hl; linarith

private theorem variance_cont {F C : V → ℝ} {M : ℝ} (hf : Continuous F) (hc : Continuous C)
    (hi : Integrable F μ) (hi₂ : Integrable (fun w => F w ^ 2) μ) (hm : (∫ w, F w ∂μ) = 0)
    (hb : ∀ w, |C w| ≤ M) (hpC : ∀ w, 0 ≤ C w)
    (hs : ∀ x y, 0 ≤ x → 0 ≤ y → (F x-F y)^2 ≤ Q (x-y)/K * ((C x+C y)/2)) :
    (∫ w, F w ^ 2 ∂μ) ≤ ∫ w, C w ∂μ := by
  have := prob g
  have hiC : Integrable C μ := Integrable.of_bound hc.aestronglyMeasurable M (Eventually.of_forall fun w => by
    rw [Real.norm_eq_abs]; exact hb w)
  let A := fun w => (|F w|+M)^2+M
  have hiA : Integrable A μ := by
    have e (w) : A w = F w^2 + 2*M*|F w| + (M^2+M) := by
      unfold A; rw [add_sq, sq_abs]; ring
    rw [show A = _ from funext e]
    exact (hi₂.add (hi.abs.const_mul _)).add (integrable_const _)
  let U := fun t w => boost t (F w) (C w)
  have hu (t : ℝ) : Continuous (U t) := by unfold U boost; fun_prop
  have hb' : ∀ᶠ t : ℝ in 𝓝 0, ∀ᵐ w ∂μ, ‖U t w‖ ≤ A w := by
    filter_upwards [continuous_abs.continuousAt.eventually (eventually_lt_nhds
      (show |(0:ℝ)| < 1 by norm_num))] with t ht
    exact Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact boost_le ht.le (hb w)
  have ht : Tendsto (fun t => ∫ w, U t w ∂μ) (𝓝 0) (𝓝 (∫ w, U 0 w ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence A (Eventually.of_forall fun t =>
      (hu t).aestronglyMeasurable) hb' hiA (Eventually.of_forall fun w =>
        (show Continuous (fun t => U t w) by unfold U boost; fun_prop).continuousAt)
  by_contra! bad
  have h₀ : 0 < ∫ w, U 0 w ∂μ := by
    simpa [U,boost,integral_sub hi₂ hiC] using sub_pos.mpr bad
  have hh := hb'.and (ht.eventually (eventually_gt_nhds h₀))
  have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by simpa using continuous_neg.tendsto (0:ℝ)
  obtain ⟨t,⟨⟨hb₁,ht₁⟩,hb₂,ht₂⟩,ht₃⟩ := ((hh.and (hn.eventually hh)).filter_mono
    (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds) |>.and self_mem_nhdsWithin).exists
  have hp := half_pos (sq_pos_of_pos (show 0 < t from ht₃))
  obtain ⟨f,hf₁,hf₂,hf₃,hf₄,hf₅⟩ := test g hf hc hi hm t
    (hiA.mono' (hu t).aestronglyMeasurable hb₁) (mul_pos hp ht₁)
  obtain ⟨b,hg₁,hg₂,hg₃,hg₄,hg₅⟩ := test g hf hc hi hm (-t)
    (hiA.mono' (hu (-t)).aestronglyMeasurable hb₂) (by rw [neg_sq]; exact mul_pos hp ht₂)
  have hl := law g
  have H := orthant_prekopa_leindler (Fin n) f b ρ (1/2) (by norm_num) (by norm_num)
    hf₁ hg₁ hl.cont hf₂ hg₂ hl.pos hf₃ hg₃ hl.finite (by
      intro x y hx hy
      rw [rpow_def_of_pos (hf₂ x), rpow_def_of_pos (hg₂ y), ← exp_add]
      refine le_trans (exp_le_exp.mpr ?_) (exp_log (hl.pos _)).le
      have e := log_gain g x y
      have hp : t*(F x-F y) ≤ Q (x-y)/(4*K) + t^2/2*(C x+C y) := by
        have hq : 0 ≤ Q (x-y)/K := div_nonneg (by
          by_cases h : x-y = 0
          · rw [h]; simp [gramQuadratic]
          exact (g.pd _ h).le) g.pos.le
        have he : Q (x-y)/(4*K) = Q (x-y)/K/4 := by ring
        rw [he]
        rcases hq.eq_or_lt with hz|hz
        · have hd := hs x y hx hy
          rw [← hz,zero_mul] at hd
          have h1 : F x-F y = 0 := sq_eq_zero_iff.mp (le_antisymm hd (sq_nonneg _))
          rw [h1,← hz, mul_zero, zero_div, zero_add]
          exact mul_nonneg (by positivity) (add_nonneg (hpC _) (hpC _))
        apply le_of_mul_le_mul_left _ hz
        linarith only [sq_nonneg (Q (x-y)/K / 2-t*(F x-F y)),
          mul_le_mul_of_nonneg_left (hs x y hx hy) (sq_nonneg t)]
      linarith only [hf₅ x,hg₅ y,e,hp])
  rw [hl.prob] at H
  exact H.not_gt (one_lt_mul_of_lt_of_le (Real.one_lt_rpow hf₄ (by norm_num))
    (Real.one_lt_rpow hg₄ (by norm_num)).le)

private theorem q_nonneg (x : V) : 0 ≤ Q x := by
  by_cases hx : x = 0
  · simp [hx,gramQuadratic]
  exact (g.pd x hx).le

private theorem r_sq (x : V) : Q x = (n:ℝ)*K * R x ^ 2 := by
  have hn := dim g
  have hk := g.pos
  rw [radialFactor, sq_sqrt (div_nonneg (q_nonneg g x) (by positivity)), mul_div_cancel₀ _ (by positivity)]

private theorem r_zero {x : V} (hx : R x = 0) : x = 0 := by
  by_contra h
  have e := r_sq g x
  rw [hx,zero_pow (by decide : 2 ≠ 0),mul_zero] at e
  exact (g.pd _ h).ne' e

private theorem w_recover (x : V) : R x • W x = x := by
  by_cases hx : x = 0
  · simp [hx, angularW]
  have hq := g.pd x hx
  have hn := dim g
  have hk := g.pos
  rw [radialFactor, sqrt_div hq.le, angularW, smul_smul, div_mul_div_cancel₀ (by positivity),
    div_self (by positivity), one_smul]

private theorem signed_coord (x : V) : K * (∑ i, x i)^2 ≤ (n:ℝ)*Q x := by
  simpa only [Fintype.card_fin, gramQuadratic] using g.signed x

private theorem s_identity (x : V) : ∑ i, x i = n * R x * S x := by
  have hn := dim g
  conv_lhs => rw [← w_recover g x]
  simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,angularS]
  field_simp

private theorem s_abs (x : V) : |S x| ≤ 1 := by
  by_cases hz : R x = 0
  · simp [r_zero g hz, angularS, angularW]
  have hn := dim g
  have hk := g.pos
  have h := signed_coord g x
  rw [s_identity g, r_sq g, mul_pow] at h
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq_abs,one_pow]
  apply le_of_mul_le_mul_left _ (show 0 < K * ((n:ℝ)*R x)^2 by positivity)
  linarith only [h]

private theorem chord (x y : V) :
    (R x - R y)^2 + (√(R x) * √(R y) * (S x-S y))^2 ≤ Q (x-y) / K / n := by
  have hr (x : V) : 0 ≤ R x := sqrt_nonneg _
  have hk := g.pos
  have hn := dim g
  by_cases hx : R x = 0
  · rw [r_zero g hx] at *
    simp only [zero_sub, angularW, angularS, smul_zero, Pi.zero_apply, sum_const_zero, zero_div,
      show R 0 = 0 by simp [radialFactor,gramQuadratic], sqrt_zero, zero_mul, neg_sq, add_zero,
      zero_pow (by decide : 2 ≠ 0), show Q (-y) = Q y by
        rw [← neg_one_smul ℝ y,gramQuadratic_smul]; ring,r_sq g y]
    field_simp; exact le_rfl
  by_cases hy : R y = 0
  · rw [r_zero g hy] at *
    simp only [sub_zero, show R 0 = 0 by simp [radialFactor,gramQuadratic], sqrt_zero,
      mul_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),add_zero,r_sq g x]
    field_simp; exact le_rfl
  let r := R x
  let s := R y
  have e : Q (s • x-r • y) = s^2 * Q x + r^2 * Q y +
      r*s*(Q (x-y)-Q x-Q y) := by
    simp only [gramQuadratic,Finset.mul_sum,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [gram,Pi.sub_apply,map_sub,map_smul,Pi.smul_apply,smul_eq_mul,
      sum_sub_distrib, ← Finset.mul_sum]
    ring
  have h := signed_coord g (s • x-r • y)
  rw [e, r_sq g x, r_sq g y] at h
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sum_sub_distrib,← Finset.mul_sum,s_identity g x,
    s_identity g y,r,s] at h
  rw [mul_pow,mul_pow,sq_sqrt (hr x),sq_sqrt (hr y),le_div_iff₀ hn,le_div_iff₀ hk]
  apply le_of_mul_le_mul_left _ (mul_pos (mul_pos hn (lt_of_le_of_ne (hr x) (Ne.symm hx)))
    (lt_of_le_of_ne (hr y) (Ne.symm hy)))
  linarith only [h]

omit g in
private theorem secant {r s f u v x y : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (he : f-u = v*(x-y)) :
    (r*f-s*u)^2 ≤ ((r-s)^2 + (√r * √s * (x-y))^2)*(f^2+u^2+v^2) := by
  have e : r*f-s*u = (√r-√s)*(√r*f+√s*u) + √r*√s*(x-y)*v := by
    linear_combination √r*√s*he - f * sq_sqrt hr + u * sq_sqrt hs
  have h : (√r*f+√s*u)^2 ≤ (√r+√s)^2*(f^2+u^2) := by
    linarith only [sq_nonneg (√r*u-√s*f), mul_nonneg (mul_nonneg (sqrt_nonneg r) (sqrt_nonneg s))
      (add_nonneg (sq_nonneg f) (sq_nonneg u))]
  let z := √r*√s*(x-y)
  let A := (√r-√s)*(√r*f+√s*u)
  have hA : A^2 ≤ (r-s)^2*(f^2+u^2) := by
    have hh := mul_le_mul_of_nonneg_left h (sq_nonneg (√r-√s))
    rw [← mul_assoc, ← mul_pow (√r-√s) (√r+√s), show (√r-√s)*(√r+√s) = r-s by
      rw [mul_comm, ← sq_sub_sq, sq_sqrt hr, sq_sqrt hs]] at hh
    exact (mul_pow _ _ _).le.trans hh
  rw [e]
  change (A+z*v)^2 ≤ ((r-s)^2+z^2)*(f^2+u^2+v^2)
  have hB : 2*A*z*v ≤ (r-s)^2*v^2 + z^2*(f^2+u^2) := by
    rcases sq_nonneg (r-s) |>.eq_or_lt with he|he
    · have h0 : A = 0 := sq_eq_zero_iff.mp (le_antisymm (by simpa [← he] using hA) (sq_nonneg _))
      rw [h0,← he, mul_zero, zero_mul, zero_mul, zero_mul, zero_add]; positivity
    apply le_of_mul_le_mul_left _ he
    linarith only [sq_nonneg ((r-s)^2*v-A*z), mul_le_mul_of_nonneg_left hA (sq_nonneg z)]
  linarith only [hA,hB]

omit g in
private theorem w_meas : Measurable W :=
  (measurable_const.div (gramQuadratic_continuous D d a).sqrt.measurable).smul measurable_id

omit g in
private theorem s_meas : Measurable S :=
  (Finset.measurable_fun_sum _ fun i _ => (measurable_pi_apply i).comp
    (show Measurable W from w_meas)).div_const _

private theorem s_cont {w : V} (hw : w ≠ 0) : ContinuousAt S w := by
  have h : ContinuousAt W w := (continuousAt_const.div (gramQuadratic_continuous D d a).sqrt.continuousAt
    (sqrt_pos.mpr (g.pd _ hw)).ne').smul continuousAt_id
  exact (show Continuous (fun x : V => (∑ i, x i)/n) by fun_prop).continuousAt.comp h

private theorem s_int {f : ℝ → ℝ} (hf : Continuous f) : Integrable (fun w => f (S w)) μ :=
  (integ g _).mpr (angular_stat_integrable g.signed (dim g) g.pos
    (F := fun x => f ((∑ i, x i) / n)) (by fun_prop))

private theorem variance {F C : V → ℝ} {M : ℝ} (hf : Continuous F)
    (hc : ∀ w, w ≠ 0 → ContinuousAt C w)
    (hi : Integrable F μ) (hi₂ : Integrable (fun w => F w ^ 2) μ) (hm : (∫ w, F w ∂μ) = 0)
    (hb : ∀ w, C w ≤ M) (hpC : ∀ w, 0 ≤ C w)
    (hs : ∀ x y, 0 ≤ x → 0 ≤ y → (F x-F y)^2 ≤ Q (x-y)/K * ((C x+C y)/2)) :
    (∫ w, F w ^ 2 ∂μ) ≤ ∫ w, C w ∂μ := by
  let U := fun (k : ℕ) (w : V) => max (C w) (M-k*‖w‖)
  have hu (k : ℕ) (w : V) : U k w ≤ M :=
    max_le (hb w) (sub_le_self _ (by positivity))
  have hl (k : ℕ) (w : V) : C w ≤ U k w := le_max_left _ _
  have hp (k : ℕ) (w : V) := (hpC w).trans (hl k w)
  have hb' (k : ℕ) (w : V) : |U k w| ≤ M := by rw [abs_of_nonneg (hp k w)]; exact hu k w
  have he (k : ℕ) : Continuous (U k) := by
    apply continuous_iff_continuousAt.mpr
    intro w
    by_cases hw : w = 0
    · subst w
      have hz : U k 0 = M := by simp [U, max_eq_right (hb 0)]
      rw [ContinuousAt,hz]
      have ht : Tendsto (fun z : V => M-k*‖z‖) (𝓝 0) (𝓝 M) := by
        simpa [ContinuousAt] using (show Continuous (fun z : V => M-k*‖z‖) by fun_prop).continuousAt (x := 0)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
        (fun _ => le_max_right _ _) (hu k)
    exact (hc w hw).max (show Continuous (fun z : V => M-k*‖z‖) by fun_prop).continuousAt
  have := prob g
  have hne : ∀ᵐ x ∂μ, x ≠ 0 := by
    let i : Fin n := ⟨0, by exact_mod_cast dim g⟩
    have hx : ∀ᵐ w : V ∂volume, w i ≠ 0 :=
      Measure.ae_eval_ne (fun _ => (volume : Measure ℝ)) i 0
    exact (show ∀ᵐ x ∂orthant (Fin n), x ≠ 0 from ae_restrict_of_ae
      (hx.mono fun w hw h => hw (congrFun h i))).filter_mono (withDensity_absolutelyContinuous _ _).ae_le
  have ht : Tendsto (fun k => ∫ w, U k w ∂μ) atTop (𝓝 (∫ w, C w ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun k => (he k).aestronglyMeasurable) (integrable_const _) (fun k => ?_) ?_
    · exact Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hb' k w
    filter_upwards [hne] with w hw
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [((tendsto_natCast_atTop_atTop.atTop_mul_const (norm_pos_iff.mpr hw)).eventually
      (eventually_ge_atTop (M-C w)))] with k hk
    exact (max_eq_left (by linarith : M-k*‖w‖ ≤ C w)).symm
  exact ge_of_tendsto' ht fun k => variance_cont g hf (he k) hi hi₂ hm (hb' k) (hp k)
    fun x y hx hy => (hs x y hx hy).trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (add_le_add (hl _ _) (hl _ _)) (by norm_num))
      (div_nonneg (q_nonneg g _) g.pos.le))

/-- The homogeneous lift costs at most twice the angular second moment.
The secant estimate avoids a smoothness assumption at the vertex. -/
theorem angular_poincare {f b : ℝ → ℝ} (hf : Continuous f) (hb : Continuous b)
    (hp : ∀ x, 0 ≤ b x) (hm : (∫ w, f (S w) ∂μ) = 0)
    (hs : ∀ x y, ∃ v, f x-f y = v*(x-y) ∧ v^2 ≤ (b x + b y)/2) :
    ((n:ℝ)-2)*(∫ w, f (S w)^2 ∂μ) ≤ ∫ w, b (S w) ∂μ := by
  let F := fun w => R w*f (S w)
  let C := fun w => (2*f (S w)^2+b (S w))/n
  have hn := dim g
  have hk := g.pos
  have hR : Continuous R := ((gramQuadratic_continuous D d a).div_const _).sqrt
  have hR₀ : R 0 = 0 := by simp [radialFactor,gramQuadratic]
  have hS (w : V) := abs_le.mp (s_abs g w)
  have hF : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro w
    by_cases hw : w = 0
    · subst w
      obtain ⟨A,hA⟩ := (show IsCompact (Set.Icc (-1:ℝ) 1) from isCompact_Icc).bddAbove_image hf.abs.continuousOn
      have e : F 0 = 0 := by simp [F,hR₀]
      rw [ContinuousAt,e,tendsto_zero_iff_abs_tendsto_zero]
      have hr : Tendsto (fun w => R w*A) (𝓝 0) (𝓝 0) := by
        simpa [hR₀] using (hR.tendsto 0).mul_const A
      refine squeeze_zero (fun _ => abs_nonneg _) (fun w => ?_) hr
      rw [Function.comp_apply,show F w = R w*f (S w) from rfl, abs_mul, abs_of_nonneg (show 0 ≤ R w from sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hA ⟨S w,hS w,rfl⟩) (sqrt_nonneg _)
    exact hR.continuousAt.mul (hf.continuousAt.comp (s_cont g hw))
  have hC (w : V) (hw : w ≠ 0) : ContinuousAt C w := by
    have := s_cont g hw
    unfold C; fun_prop
  have hmf : Measurable (fun w => f (S w)) := hf.measurable.comp (show Measurable S from s_meas)
  have hr (r : ℝ) (hr : 0 < r) (w : V) : f (S (r • w)) = f (S w) := by
    rw [angularS,angularS,angularW_smul D d a K hr]
  have hfi := s_int g hf
  have hfi₂ : Integrable (fun w => f (S w)^2) μ := s_int g (hf.pow 2)
  have hi := (integ g _).mp hfi
  have he := signed_radial_first_moment g.signed hn hk hmf hr hi
  have hmF : (∫ w, F w ∂μ) = 0 := by
    rw [expect g] at hm ⊢
    simp only [F,mul_assoc]
    exact he.trans (by rw [hm,mul_zero])
  obtain ⟨hi₂,he₂⟩ := orthant_radial_moment g.signed hn hk (F := fun w => f (S w)^2)
    (hmf.pow_const _) (fun _ => sq_nonneg _) (fun r hr' w => by rw [hr r hr'])
    ((integ g _).mp hfi₂)
  have hsq (w) : F w ^ 2 * ρ w = Q w * (f (S w)^2*ρ w) / (n*K) := by
    unfold F
    rw [r_sq g,mul_pow]; field_simp
  have hiF₂ : Integrable (fun w => F w ^ 2) μ := by
    rw [integ g]; simp_rw [hsq]; exact hi₂.div_const _
  have hiF := ((memLp_two_iff_integrable_sq hF.aestronglyMeasurable).mpr hiF₂)
  have := prob g
  have heF : (∫ w, F w^2 ∂μ) = ∫ w, f (S w)^2 ∂μ := by
    rw [expect g, expect g]
    simp_rw [hsq]; rw [integral_div, he₂, mul_div_cancel_left₀ _ (by positivity)]
  obtain ⟨M,hM⟩ := (show IsCompact (Set.Icc (-1:ℝ) 1) from isCompact_Icc).bddAbove_image
    (show Continuous (fun x => (2*f x^2+b x)/n) by fun_prop).continuousOn
  have h := variance g hF hC (hiF.integrable (by norm_num)) hiF₂ hmF
    (fun w => hM ⟨S w,hS w,rfl⟩) (fun w => div_nonneg
      (add_nonneg (by positivity) (hp _)) hn.le) (by
      intro x y _ _
      obtain ⟨v,hv,hb'⟩ := hs (S x) (S y)
      refine (secant (show 0 ≤ R x from sqrt_nonneg _) (show 0 ≤ R y from sqrt_nonneg _) hv).trans
        ((mul_le_mul (chord g x y) (add_le_add_right hb' _) (by positivity)
          (div_nonneg (div_nonneg (q_nonneg g _) hk.le) hn.le)).trans_eq ?_)
      unfold C; ring)
  unfold C at h
  rw [heF, integral_div, integral_add (hfi₂.const_mul _) (s_int g hb), integral_const_mul,
    le_div_iff₀ hn] at h
  linarith only [h]

/-- The two angular centered moments in (C7), without spectral assumptions
other than the signed Gram geometry. -/
theorem s_moments :
    let z := ∫ w, S w ∂μ
    (∫ w, (S w-z)^2 ∂μ) ≤ 1/((n:ℝ)-2) ∧
    (∫ w, (S w-z)^4 ∂μ) ≤ 5/((n:ℝ)-2)^2 := by
  intro z
  have := prob g
  have hn : 0 < (n:ℝ)-2 := by linarith [g.dim]
  let v := ∫ w, (S w-z)^2 ∂μ
  have hv : 0 ≤ v := integral_nonneg fun _ => sq_nonneg _
  have hi : Integrable S μ := s_int g continuous_id
  have hi₂ : Integrable (fun w => (S w-z)^2) μ := s_int g (f := fun x => (x-z)^2) (by fun_prop)
  have hi₄ : Integrable (fun w => (S w-z)^4) μ := s_int g (f := fun x => (x-z)^4) (by fun_prop)
  have h₂ : v ≤ 1/((n:ℝ)-2) := by
    have h := angular_poincare g (f := fun x => x-z) (b := fun _ => 1) (by fun_prop)
      continuous_const (fun _ => zero_le_one) (by
        rw [integral_sub hi (integrable_const _)]; simp [z])
      (fun x y => ⟨1,by ring,by norm_num⟩)
    simp only [integral_const,probReal_univ,one_smul] at h
    exact (le_div_iff₀ hn).mpr ((mul_comm _ _).le.trans h)
  refine ⟨h₂,?_⟩
  have h := angular_poincare g (f := fun x => (x-z)^2-v) (b := fun x => 4*(x-z)^2)
    (by fun_prop) (by fun_prop) (fun _ => by positivity) (by
      rw [integral_sub hi₂ (integrable_const _)]; simp [v])
    (fun x y => ⟨x-z+(y-z),by ring,by linarith only [sq_nonneg (x-y)]⟩)
  have he : (∫ w, ((S w-z)^2-v)^2 ∂μ) = (∫ w, (S w-z)^4 ∂μ) - v^2 := by
    simp_rw [show ∀ w, ((S w-z)^2-v)^2 = (S w-z)^4-2*v*(S w-z)^2+v^2 from fun w => by ring]
    have hi' : Integrable (fun w => (S w-z)^4-2*v*(S w-z)^2) μ :=
      hi₄.sub (hi₂.const_mul _)
    rw [integral_add hi' (integrable_const _), integral_sub hi₄ (hi₂.const_mul _),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    unfold v; ring
  rw [he,integral_const_mul] at h
  have h₄ : (∫ w, (S w-z)^4 ∂μ) - v^2 ≤ 4*v/((n:ℝ)-2) :=
    (le_div_iff₀ hn).mpr ((mul_comm _ _).le.trans h)
  calc
    _ ≤ 4*v/((n:ℝ)-2) + v^2 := sub_le_iff_le_add.mp h₄
    _ ≤ 4*(1/((n:ℝ)-2))/((n:ℝ)-2) + (1/((n:ℝ)-2))^2 := by gcongr
    _ = _ := by field_simp; ring

private theorem w_int (i : Fin n) (k : ℕ) : Integrable (fun w => W w i ^ k) μ :=
  (integ g _).mpr (angular_stat_integrable g.signed (dim g) g.pos
    (F := fun x => x i^k) (by fun_prop))

omit g in
private theorem w_pos (i : Fin n) {w : V} (hw : 0 ≤ w) : 0 ≤ W w i :=
  mul_nonneg (div_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) (hw i)

private theorem mean_pos (i : Fin n) : 0 ≤ m i := by
  rw [angularMean, ← expect g]
  exact integral_nonneg_of_ae (ae_pos.mono fun _ hw => w_pos i hw)

private theorem column (i : Fin n) (k : ℕ) (hk : 1 ≤ k) :
    Integrable (fun w : V => w i^k) μ ∧
    (∫ w : V, w i^k ∂μ) ≤ (k.factorial:ℝ)*(m i)^k := by
  let ν := (μ).map (fun w => w i)
  have := prob g
  have : IsProbabilityMeasure ν := by
    constructor
    rw [show ν = (μ).map _ from rfl, Measure.map_apply (measurable_pi_apply i) MeasurableSet.univ]
    simp
  have hc : ScalarLogConcave ν :=
    gram_projection g.signed g.pos (by simpa using dim g) LinearMap.id i
  have hp : ∀ᵐ w ∂μ, 0 ≤ w := ae_pos
  have hp' : ∀ᵐ x ∂ν, 0 ≤ x := (ae_map_iff (measurable_pi_apply i).aemeasurable
    measurableSet_Ici).mpr (hp.mono fun _ hw => hw i)
  have h0 : ν.real (Set.Ici 0) = 1 := by
    calc
      _ = ν.real Set.univ := by
        apply measureReal_congr
        filter_upwards [hp'] with x hx
        simp [hx]
      _ = _ := probReal_univ
  have he (x : ℝ) : ν.real {z | x < |z|} = ν.real (Set.Ioi x) := by
    apply measureReal_congr
    filter_upwards [hp'] with z hz
    simp [abs_of_nonneg hz]
  obtain ⟨hi,h⟩ := moments_of_tail ν (fun x y hx hy => by
    rw [he,he,he]
    simpa only [h0,one_mul] using open_ray_product ν hc hx hy) k hk
  have hm : Measurable (fun w : V => w i) := measurable_pi_apply _
  have e (w : V) (hw : 0 ≤ w) : |w i|^k = w i^k := by rw [abs_of_nonneg (hw i)]
  have hpow : Continuous (fun z : ℝ => |z|^k) := by fun_prop
  refine ⟨((integrable_map_measure hpow.aestronglyMeasurable hm.aemeasurable).mp hi).congr
    (hp.mono e),?_⟩
  unfold ν at h
  rw [integral_map hm.aemeasurable hpow.aestronglyMeasurable,
    integral_map hm.aemeasurable continuous_abs.aestronglyMeasurable,
    integral_congr_ae (hp.mono e),
    integral_congr_ae (show (fun w => |w i|) =ᵐ[μ] fun w => w i from
      hp.mono fun w hw => abs_of_nonneg (hw i))] at h
  have em : (∫ w : V, w i ∂μ) = radialScale n * m i := by
    rw [expect g]
    simpa only [mul_comm] using (angularW_coordinate_mean g.signed (dim g) g.pos i).2
  refine h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (integral_nonneg_of_ae (hp.mono fun _ hw => hw i)) ?_ k) (Nat.cast_nonneg _))
  rw [em]
  exact mul_le_of_le_one_left (mean_pos g i) (radialScale_bounds (dim g)).2

theorem column_moments (i : Fin n) :
    (∫ w, W w i^2 ∂μ) ≤ 2*(m i)^2 ∧ (∫ w, W w i^4 ∂μ) ≤ 24*(m i)^4 := by
  have hn := dim g
  have hk := g.pos
  constructor
  · rw [expect g, (angularW_moment g.signed hn hk (H := fun w => w i ^ 2)
      (by fun_prop) (fun _ => sq_nonneg _) (fun r w => by simp [mul_pow])).2, ← expect g]
    simpa using (column g i 2 (by decide)).2
  · obtain ⟨hi,he⟩ := orthant_radial_moment g.signed hn hk (F := fun w => W w i^4)
      (((measurable_pi_apply i).comp (show Measurable W from w_meas)).pow_const _)
      (fun _ => by positivity) (fun r hr x => by rw [angularW_smul D d a K hr])
      ((integ g _).mp (w_int g i 4))
    have hsq (w : V) : w i^2 * W w i^2 * ρ w = Q w * (W w i^4 * ρ w) / (n*K) := by
      have hw : w i = R w * W w i := (congrFun (w_recover g w) i).symm
      rw [r_sq g,hw]
      field_simp
    have hc : Integrable (fun w => w i^2 * W w i^2) μ := by
      rw [integ g]; simp_rw [hsq]; exact hi.div_const _
    have h₄ : (∫ w, w i^2*W w i^2 ∂μ) = ∫ w, W w i^4 ∂μ := by
      rw [expect g,expect g]; simp_rw [hsq]
      rw [integral_div,he,mul_div_cancel_left₀ _ (by positivity)]
    obtain ⟨hw,hw'⟩ := column g i 4 (by decide)
    norm_num [Nat.factorial] at hw'
    have h := integral_mono (hc.const_mul 2) (hw.add (w_int g i 4))
      (show ∀ w : V, 2*(w i^2 * W w i^2) ≤ w i^4 + W w i^4 from
        fun w => by linarith only [sq_nonneg (w i^2 - W w i^2)])
    simp only [Pi.add_apply] at h
    rw [integral_const_mul,h₄,integral_add hw (w_int g i 4)] at h
    linarith only [h,hw']

theorem exit_distance {w : V} (hw : 0 ≤ w) (i : Fin n) :
    |T i w-S w| ≤ (1/√K+1/√n)/√n * W w i := by
  have hn := dim g
  have hk := g.pos
  by_cases hz : R w = 0
  · simp [r_zero g hz,exitT,angularS,angularW,deleteCoord]
  have hr : 0 < R w := (sqrt_nonneg _).lt_of_ne (Ne.symm hz)
  let y := deleteCoord i w
  have hq : Q (w-y) = w i^2 := by
    have hy : w-y = w i • Pi.single i (1:ℝ) := sub_sub_cancel _ _
    rw [hy,gramQuadratic_smul]
    have e : Q (Pi.single i (1:ℝ)) = 1 := by
      rw [gramQuadratic, sum_eq_single i]
      · simp [gram,g.diag i,g.da]
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · simp
    rw [e,mul_one]
  have hR : |R w-R y| ≤ w i/(√K*√n) := by
    apply le_of_sq_le_sq _ (div_nonneg (hw i) (by positivity))
    rw [sq_abs,div_pow,mul_pow,sq_sqrt hk.le,sq_sqrt hn.le,← hq,← div_div]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans (chord g w y)
  have hy : ∑ j, y j = (∑ j, w j)-w i := by
    simp [y,deleteCoord,sum_sub_distrib,← Finset.mul_sum]
  have e : R w * (T i w-S w) = (R w-R y)*S y - w i/n := by
    rw [s_identity g y,s_identity g w] at hy
    change R w * (S y-S w) = _
    field_simp; linarith only [hy]
  have hw' : w i = R w * W w i := (congrFun (w_recover g w) i).symm
  apply le_of_mul_le_mul_left _ hr
  rw [← abs_of_pos hr, ← abs_mul, e, abs_of_pos hr]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_of_nonneg (div_nonneg (hw i) hn.le)]
  refine (add_le_add_left ((mul_le_of_le_one_right (abs_nonneg _) (s_abs g y)).trans hR) _).trans_eq ?_
  rw [hw']
  field_simp
  linear_combination W w i * √K * sq_sqrt hn.le

omit g in
private theorem norm_add_bound {x y z : V} {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hx : (∑ i, x i^2) ≤ A^2) (hy : (∑ i, y i^2) ≤ B^2)
    (hz : ∀ i, |z i| ≤ x i+y i) : (∑ i, z i^2) ≤ (A+B)^2 := by
  have hxy : (∑ i, x i*y i) ≤ A*B := by
    apply le_of_sq_le_sq _ (mul_nonneg ha hb)
    rw [mul_pow]
    exact (sum_mul_sq_le_sq_mul_sq univ x y).trans (mul_le_mul hx hy (by positivity) (sq_nonneg _))
  refine (sum_le_sum (s := univ) (fun i _ => ?_ : ∀ i ∈ univ, z i^2 ≤ (x i+y i)^2)).trans ?_
  · rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hz i) _
  simp only [add_sq, sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  linarith only [hx,hy,hxy]

omit g in
private theorem lp_two {f : V → ℝ} (hf : Measurable f) :
    lpNorm f 2 μ ^ 2 = ∫ w, f w^2 ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
  norm_num [Real.rpow_two, ← Real.sqrt_eq_rpow, Real.norm_eq_abs]
  exact sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

omit g in
private theorem lp_four {f : V → ℝ} (hf : Measurable f) :
    lpNorm f 4 μ ^ 4 = ∫ w, f w^4 ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
  have e (x : ℝ) : ‖x‖^(4:ℝ) = x^4 := by
    rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, rpow_natCast, Real.norm_eq_abs,
      show 4 = 2*2 by decide, pow_mul, sq_abs, ← pow_mul]
  rw [show (4:ENNReal).toReal = 4 by norm_num]
  simp_rw [e]
  rw [← Real.rpow_mul_natCast (by exact integral_nonneg fun _ => by positivity)]
  norm_num

omit g in
private def length (x : V) := √(∑ i, x i^2)

omit g in
private theorem length_sq (x : V) : length x ^ 2 = ∑ i, x i^2 :=
  sq_sqrt (by positivity)

omit g in
private theorem length_meas : Measurable (length (n := n)) := by
  unfold length; fun_prop

private theorem length_moments :
    lpNorm (fun w => length (W w)) 2 μ ≤ √2 * length m ∧
    lpNorm (fun w => length (W w)) 4 μ ≤ √(√24) * length m := by
  have hl : Measurable (fun w => length (W w)) := length_meas.comp w_meas
  have hpos : 0 ≤ length m := sqrt_nonneg _
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [lp_two hl, mul_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 2), length_sq]
    simp_rw [length_sq]
    rw [integral_finsetSum _ (fun i _ => w_int g i 2), Finset.mul_sum]
    exact sum_le_sum fun i _ => (column_moments g i).1
  let Y := fun i w => W w i^2
  have hm (i) : Measurable (Y i) :=
    ((measurable_pi_apply i).comp (show Measurable W from w_meas)).pow_const _
  have hi (i) : MemLp (Y i) 2 μ := by
    apply (memLp_two_iff_integrable_sq (hm i).aestronglyMeasurable).mpr
    simp only [Y,← pow_mul]; exact w_int g i 4
  have h (i) : lpNorm (Y i) 2 μ ≤ √24 * m i^2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [lp_two (hm i),mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 24),← pow_mul]
    simp only [Y,← pow_mul]
    exact (column_moments g i).2
  have hs : lpNorm (∑ i, Y i) 2 μ ≤ √24 * length m^2 := by
    rw [length_sq,Finset.mul_sum]
    exact (lpNorm_sum_le (fun i _ => hi i) (by norm_num)).trans (sum_le_sum fun i _ => h i)
  have he : lpNorm (fun w => length (W w)) 4 μ ^ 2 = lpNorm (∑ i, Y i) 2 μ := by
    apply (sq_eq_sq₀ (sq_nonneg _) lpNorm_nonneg).mp
    rw [← pow_mul, show 2*2 = 4 by decide, lp_four hl,
      lp_two (show Measurable (∑ i, Y i) by
        rw [Finset.sum_fn]
        exact Finset.measurable_sum _ (fun i _ => hm i))]
    simp only [show 4 = 2*2 by decide, pow_mul,length_sq,Finset.sum_apply,Y]
  apply le_of_sq_le_sq _ (by positivity)
  rw [he,mul_pow,sq_sqrt (sqrt_nonneg _)]
  exact hs

variable {ℓ T₀ bmax err aT Lmax m₂ m₄ : ℝ}

private theorem mean_length (hcent : ∑ i, (m i-ℓ)^2 ≤ bmax^2) (hl : ℓ ≤ Lmax)
    (hb : 0 ≤ bmax) (hL : 0 ≤ Lmax) : length m ≤ √n*Lmax+bmax := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [length_sq]
  apply norm_add_bound (x := fun _ => Lmax) (y := fun i => |m i-ℓ|) (by positivity) hb
  · simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_pow,sq_sqrt (Nat.cast_nonneg _)]
    exact le_rfl
  · simpa only [sq_abs] using hcent
  intro i
  rw [abs_of_nonneg (mean_pos g i)]
  linarith only [hl,le_abs_self (m i-ℓ)]

private theorem center_bound (hcent : ∑ i, (m i-ℓ)^2 ≤ bmax^2) (hT : |T₀-ℓ| ≤ err/n)
    (hb : 0 ≤ bmax) : √n*|(∫ w, S w ∂μ)-T₀| ≤ bmax+err/√n := by
  have hn := dim g
  have h : (∫ w, S w ∂μ) = (∑ i, m i)/n := by
    rw [expect g]
    simp only [angularS, angularMean, div_mul_eq_mul_div, integral_div, Finset.sum_mul]
    rw [integral_finsetSum _ (fun i _ => angular_stat_integrable g.signed hn g.pos (continuous_apply i))]
  have h₁ : |∑ i, (m i-ℓ)| ≤ √n * bmax := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs, mul_pow, sq_sqrt hn.le]
    have hh := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin n => (1:ℝ)) (fun i => m i-ℓ)
    simp only [one_mul, one_pow, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hcent hn.le)
  have h₂ : √n*|(∫ w, S w ∂μ)-ℓ| ≤ bmax := by
    rw [h,show (∑ i, m i)/n-ℓ = (∑ i, (m i-ℓ))/n by
      rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; field_simp,
      abs_div,abs_of_pos hn]
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h₁ hn.le) (sqrt_nonneg _)).trans_eq ?_
    rw [← mul_div_assoc,← mul_assoc, mul_self_sqrt hn.le,mul_div_cancel_left₀ _ hn.ne']
  have ht := mul_le_mul_of_nonneg_left hT (sqrt_nonneg (n:ℝ))
  rw [show √n*(err/n) = err/√n by field_simp; rw [sq_sqrt hn.le, mul_comm]] at ht
  refine (mul_le_mul_of_nonneg_left (abs_sub_le _ ℓ _) (sqrt_nonneg _)).trans ?_
  rw [mul_add,abs_sub_comm ℓ]
  exact add_le_add h₂ ht

omit g in
private def deviation (D' : Operator (Fin n)) (K' C : ℝ) (w : V) :=
  length (fun i => exitT D' (regularD n K') (regularA n K') K' i w-C)

omit g in
private theorem dev_meas : Measurable (deviation D K T₀) :=
  length_meas.comp (show Measurable (fun w i => T i w-T₀) from Measurable.of_eval fun i =>
    (exitField_measurable D d a K measurable_id i).sub measurable_const)

private theorem dev_pointwise (hcent : ∑ i, (m i-ℓ)^2 ≤ bmax^2)
    (hT : |T₀-ℓ| ≤ err/n) (ha : 1/√K+1/√n ≤ aT) (hb : 0 ≤ bmax)
    (he : 0 ≤ err) {w : V} (hw : 0 ≤ w) :
    deviation D K T₀ w ≤ √n*|S w-(∫ x, S x ∂μ)| + (bmax+err/√n) + aT/√n*length (W w) := by
  let z := ∫ x, S x ∂μ
  have hn := dim g
  have hat : 0 ≤ aT := le_trans (by positivity) ha
  have hl : 0 ≤ length (W w) := sqrt_nonneg _
  have h : √n*|S w-T₀| ≤ √n*|S w-z| + (bmax+err/√n) := by
    refine (mul_le_mul_of_nonneg_left (abs_sub_le _ z _) (sqrt_nonneg _)).trans ?_
    rw [mul_add]
    exact add_le_add le_rfl (center_bound g hcent hT hb)
  apply le_of_sq_le_sq _ (by positivity)
  rw [deviation,length_sq]
  apply norm_add_bound (x := fun _ => |S w-T₀|) (y := fun i => aT/√n * W w i)
    (by positivity) (by positivity)
  · have h' := pow_le_pow_left₀ (by positivity) h 2
    rw [mul_pow,sq_sqrt hn.le] at h'
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact h'
  · simp only [mul_pow,← Finset.mul_sum, length_sq]; exact le_rfl
  intro i
  refine (abs_sub_le _ (S w) _).trans ?_
  rw [add_comm]
  have hW : 0 ≤ W w i := w_pos i hw
  exact add_le_add le_rfl ((exit_distance g hw i).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ha (sqrt_nonneg _)) hW))

private theorem dev_bound (hcent : ∑ i, (m i-ℓ)^2 ≤ bmax^2)
    (hl : ℓ ≤ Lmax) (hT : |T₀-ℓ| ≤ err/n) (ha : 1/√K+1/√n ≤ aT)
    (hb : 0 ≤ bmax) (he : 0 ≤ err) (hL : 0 ≤ Lmax)
    (p : ENNReal) (hp : 1 ≤ p) (hp' : p ≠ ⊤) {A c : ℝ} (hc : 0 ≤ c)
    (hs : lpNorm (fun w => √n * |S w-(∫ x, S x ∂μ)|) p μ ≤ A)
    (hw : lpNorm (fun w => length (W w)) p μ ≤ c * length m) :
    lpNorm (deviation D K T₀) p μ ≤ A + bmax + err/√n + c*aT*(Lmax+bmax/√n) := by
  have := prob g
  have hn := dim g
  have hat : 0 ≤ aT := le_trans (by positivity) ha
  let z := ∫ x, S x ∂μ
  let f := fun w => √n * |S w-z|
  let b := fun _ : V => bmax+err/√n
  let h := fun w => length (W w)
  let r := aT/√n
  have hr : 0 ≤ r := by unfold r; positivity
  have hf : MemLp f p μ := by
    have hm : Measurable S := s_meas
    apply MemLp.of_bound (C := √n*(1+|z|)) (by unfold f; fun_prop)
    filter_upwards with w
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ f w by unfold f; positivity)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (s_abs g _) le_rfl)) (sqrt_nonneg _)
  have hh : MemLp h p μ := by
    apply MemLp.of_bound (length_meas.comp (show Measurable W from w_meas)).aestronglyMeasurable
      (√((n:ℝ)*n^2))
    filter_upwards [show ∀ᵐ w ∂μ, 0 ≤ w from ae_pos] with w hw'
    change ‖length (W w)‖ ≤ _
    rw [Real.norm_of_nonneg (show 0 ≤ length (W w) from sqrt_nonneg _)]
    apply sqrt_le_sqrt
    have e (i) : W w i^2 ≤ (n:ℝ)^2 := by
      rw [← sq_abs, ← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((norm_le_pi_norm _ i).trans (angularW_norm_le g.signed hn g.pos hw')) _
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      (sum_le_sum (s := univ) (fun i _ => e i))
  have hb' : MemLp b p μ := memLp_const _
  have hsum := (hf.add hb').add (hh.const_smul r)
  have hd : lpNorm (deviation D K T₀) p μ ≤ lpNorm (f+b+r • h) p μ := by
    apply ENNReal.toReal_mono hsum.eLpNorm_ne_top
    apply eLpNorm_mono_ae dev_meas.aestronglyMeasurable
    filter_upwards [show ∀ᵐ w ∂μ, 0 ≤ w from ae_pos] with w hw'
    rw [Real.norm_of_nonneg (show 0 ≤ deviation D K T₀ w from sqrt_nonneg _),Real.norm_eq_abs]
    exact (dev_pointwise g hcent hT ha hb he hw').trans (le_abs_self _)
  have hconst : lpNorm b p μ = bmax+err/√n := by
    unfold b
    rw [lpNorm_const' (by exact ne_of_gt (lt_of_lt_of_le zero_lt_one hp)) hp',
      probReal_univ, Real.one_rpow, mul_one, Real.norm_of_nonneg (by positivity)]
  have hmul : lpNorm (r • h) p μ ≤ c*aT*(Lmax+bmax/√n) := by
    rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hr]
    refine (mul_le_mul_of_nonneg_left (hw.trans (mul_le_mul_of_nonneg_left
      (mean_length g hcent hl hb hL) hc)) hr).trans_eq ?_
    unfold r; field_simp
  refine hd.trans ((lpNorm_add_le (hf.add hb') hp).trans ?_)
  rw [add_assoc A bmax]
  exact add_le_add ((lpNorm_add_le hf hp).trans (add_le_add hs hconst.le)) hmul

/-- Quantitative (C7) for the actual normalized angular section. -/
theorem c7 (hn : 41 ≤ (n:ℝ)) (hcent : ∑ i, (m i-ℓ)^2 ≤ bmax^2)
    (hl : ℓ ≤ Lmax) (hT : |T₀-ℓ| ≤ err/n) (ha : 1/√K+1/√n ≤ aT)
    (hb : 0 ≤ bmax) (he : 0 ≤ err) (hL : 0 ≤ Lmax)
    (hm₂ : √((n:ℝ)/(n-2))+bmax+err/√n + √2*aT*(Lmax+bmax/√n) ≤ m₂)
    (hm₄ : √(√5)*√((n:ℝ)/(n-2))+bmax+err/√n + √(√24)*aT*(Lmax+bmax/√n) ≤ m₄) :
    (∫ w, (∑ i, (T i w-T₀)^2) * ρ w ∂orthant (Fin n)) ≤ m₂^2 ∧
    (∫ w, (∑ i, (T i w-T₀)^2)^2 * ρ w ∂orthant (Fin n)) ≤ m₄^4 := by
  have hn' : 0 < (n:ℝ)-2 := by linarith
  let z := ∫ w, S w ∂μ
  let f := fun w => √n*|S w-z|
  have hf : Measurable f := by have h : Measurable S := s_meas; unfold f; fun_prop
  obtain ⟨hs₂,hs₄⟩ := s_moments g
  obtain ⟨hw₂,hw₄⟩ := length_moments g
  have hd : Measurable (deviation D K T₀) := dev_meas
  constructor
  · have hf₂ : lpNorm f 2 μ ≤ √((n:ℝ)/(n-2)) := by
      apply le_of_sq_le_sq _ (sqrt_nonneg _)
      rw [lp_two hf,sq_sqrt (by positivity)]
      simp only [f,mul_pow,sq_abs,sq_sqrt (Nat.cast_nonneg n),integral_const_mul]
      exact (mul_le_mul_of_nonneg_left hs₂ (Nat.cast_nonneg _)).trans_eq (by ring)
    have h := pow_le_pow_left₀ lpNorm_nonneg ((dev_bound g hcent hl hT ha hb he hL
      2 (by norm_num) (by norm_num) (sqrt_nonneg _) hf₂ hw₂).trans hm₂) 2
    rw [lp_two hd,expect g] at h
    simpa only [deviation,length_sq] using h
  · have hf₄ : lpNorm f 4 μ ≤ √(√5)*√((n:ℝ)/(n-2)) := by
      apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
      rw [lp_four hf]
      simp only [f,show 4 = 2*2 by decide,pow_mul,mul_pow,sq_abs,sq_sqrt (Nat.cast_nonneg n),
        sq_sqrt (by positivity : 0 ≤ (n:ℝ)/(n-2)),sq_sqrt (sqrt_nonneg 5),
        sq_sqrt (by norm_num : (0:ℝ) ≤ 5),integral_const_mul]
      simp only [show 4 = 2*2 by decide, pow_mul] at hs₄
      refine (mul_le_mul_of_nonneg_left hs₄ (sq_nonneg (n:ℝ))).trans_eq ?_
      rw [div_pow]; ring
    have h := pow_le_pow_left₀ lpNorm_nonneg ((dev_bound g hcent hl hT ha hb he hL
      4 (by norm_num) (by norm_num) (sqrt_nonneg _) hf₄ hw₄).trans hm₄) 4
    rw [lp_four hd,expect g] at h
    simpa only [deviation,show 4 = 2*2 by decide,pow_mul,length_sq] using h

end
end SphericalCovering.AngularLoss.Exterior
