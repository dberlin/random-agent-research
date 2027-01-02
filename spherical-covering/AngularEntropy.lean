module

public import Prekopa
public import CoverReduction

@[expose] public section

/-!
# Forward entropy by interpolation of Gaussian potentials

The argument uses Prékopa–Leindler for continuous positive functions on the
orthant, not a log-Sobolev or transport estimate. For each `0 < e < d` a
small interpolation parameter makes the residual quadratic form dominate
`e I`. Completing the square leaves a defect `A` with nonpositive mean.
Only the scalar bound is passed to the limit `e ↑ d`.
-/

namespace SphericalCovering.AngularLoss

open Finset MeasureTheory Filter Topology

noncomputable section

variable {ι : Type*} [Fintype ι] {D : Operator ι} {K d a : ℝ}

/-- Symmetry in coordinate form; unlike (M) this is a property of the Gram
matrix itself, not merely of its quadratic form. -/
def SymmetricDeformation (D : Operator ι) : Prop :=
  ∀ x y : ι → ℝ, (∑ i, x i * D y i) = ∑ i, y i * D x i

/-- Replace the positive half of the exponential by its tangent. This
preserves strict positivity and avoids assuming exponential integrability
of any additional random variable. -/
private def tangentExp (b : ℝ) : ℝ := Real.exp (min 0 b) + max 0 b

private theorem tangentExp_bounds (b : ℝ) :
    0 < tangentExp b ∧ 1 + b ≤ tangentExp b ∧ tangentExp b ≤ Real.exp b ∧
    tangentExp b ≤ 1 + |b| := by
  rcases le_total 0 b with h | h
  · rw [tangentExp, min_eq_left h, max_eq_right h, Real.exp_zero, abs_of_nonneg h]
    exact ⟨by positivity, le_rfl, by linarith only [Real.add_one_le_exp b], le_rfl⟩
  · rw [tangentExp, min_eq_right h, max_eq_left h, add_zero]
    exact ⟨Real.exp_pos _, by linarith only [Real.add_one_le_exp b], le_rfl,
      by linarith only [Real.exp_le_exp.mpr h, Real.exp_zero, abs_nonneg b]⟩

private theorem tangent_test {ρ A : (ι → ℝ) → ℝ} {E : ℝ} (h : Law ρ D E)
    (hA : Continuous A) (hi : Integrable (fun x => ρ x * A x) (orthant ι)) :
    ∃ f : (ι → ℝ) → ℝ, Continuous f ∧ (∀ x, 0 < f x) ∧ Integrable f (orthant ι) ∧
      (∀ x, Real.log (f x) ≤ Real.log (ρ x) + A x) ∧
      1 + (∫ x, ρ x * A x ∂orthant ι) ≤ ∫ x, f x ∂orthant ι := by
  let f := fun x => ρ x * tangentExp (A x)
  have hf : Continuous f :=
    h.cont.mul ((continuous_const.min hA).rexp.add (continuous_const.max hA))
  have hpos (x) : 0 < f x := mul_pos (h.pos x) (tangentExp_bounds _).1
  have hfi : Integrable f (orthant ι) := by
    refine (h.finite.add hi.abs).mono' hf.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_pos (hpos x), Pi.add_apply, abs_mul, abs_of_pos (h.pos x)]
    unfold f
    linarith only [mul_le_mul_of_nonneg_left (tangentExp_bounds (A x)).2.2.2 (h.pos x).le]
  refine ⟨f, hf, hpos, hfi, ?_, ?_⟩
  · intro x
    unfold f
    rw [Real.log_mul (h.pos x).ne' (tangentExp_bounds _).1.ne']
    exact add_le_add_right ((Real.log_le_iff_le_exp (tangentExp_bounds _).1).mpr
      (tangentExp_bounds _).2.2.1) _
  · rw [← h.prob, ← integral_add h.finite hi]
    apply integral_mono (h.finite.add hi) hfi
    intro x
    change ρ x + ρ x * A x ≤ ρ x * tangentExp (A x)
    linarith only [mul_le_mul_of_nonneg_left (tangentExp_bounds (A x)).2.1 (h.pos x).le]

/-- A finite-step integrated consequence of a log interpolation inequality. -/
private theorem mean_defect
    {ρ τ A : (ι → ℝ) → ℝ} {E E₀ t : ℝ} (h : Law ρ D E) (h₀ : Law τ D E₀)
    (hA : Continuous A) (hi : Integrable (fun x => ρ x * A x) (orthant ι))
    (ht : 0 < t) (ht' : t < 1)
    (hbound : ∀ x y, (1-t) * Real.log (ρ x) + t * Real.log (τ y) + t * A x ≤
      Real.log (ρ ((1-t) • x + t • y))) : (∫ x, ρ x * A x ∂orthant ι) ≤ 0 := by
  let c := t / (1-t)
  have h1 := sub_pos.mpr ht'
  have hc : 0 < c := div_pos ht h1
  have hct : (1-t)*c = t := mul_div_cancel₀ _ h1.ne'
  have hci : Integrable (fun x => ρ x * (c * A x)) (orthant ι) := by
    simp_rw [mul_left_comm (ρ _) c]
    exact hi.const_mul c
  obtain ⟨f, hf, hpos, hfi, hlog, hb⟩ := tangent_test (A := fun x => c * A x) h
    (continuous_const.mul hA) hci
  have hp (x y : ι → ℝ) : f x ^ (1-t) * τ y ^ t ≤ ρ ((1-t) • x + t • y) := by
    rw [Real.rpow_def_of_pos (hpos x), Real.rpow_def_of_pos (h₀.pos y), ← Real.exp_add]
    refine le_trans (Real.exp_le_exp.mpr ?_) (Real.exp_log (h.pos _)).le
    linarith only [hbound x y, mul_le_mul_of_nonneg_left (hlog x) h1.le,
      congrArg (fun b : ℝ => b * A x) hct]
  have hpl := orthant_prekopa_leindler ι f τ ρ t ht ht' hf h₀.cont h.cont hpos h₀.pos h.pos
    hfi h₀.finite h.finite (fun x y _ _ => hp x y)
  rw [h₀.prob, h.prob, Real.one_rpow, mul_one] at hpl
  have hmass : (∫ x, f x ∂orthant ι) ≤ 1 := by
    apply (Real.rpow_le_rpow_iff (integral_nonneg fun x => (hpos x).le) zero_le_one h1).mp
    rwa [Real.one_rpow]
  simp_rw [mul_left_comm (ρ _) c, integral_const_mul] at hb
  exact nonpos_of_mul_nonpos_right (by linarith only [hb, hmass] :
    c * (∫ x, ρ x * A x ∂orthant ι) ≤ 0) hc

private theorem midpoint_defect {ρ τ A B : (ι → ℝ) → ℝ} {E E₀ : ℝ}
    (h : Law ρ D E) (h₀ : Law τ D E₀)
    (ha : Continuous A) (hb : Continuous B)
    (hia : Integrable (fun x => τ x * A x) (orthant ι))
    (hib : Integrable (fun y => ρ y * B y) (orthant ι))
    (hbound : ∀ x y, Real.log (τ x) + A x + (Real.log (ρ y) + B y) ≤
      2 * Real.log (τ ((1-(1/2:ℝ)) • x + (1/2:ℝ) • y))) :
    (∫ x, τ x * A x ∂orthant ι) + (∫ y, ρ y * B y ∂orthant ι) ≤ 0 := by
  let c := ((∫ x, τ x * A x ∂orthant ι) - (∫ y, ρ y * B y ∂orthant ι))/2
  have hia' : Integrable (fun x => τ x * (A x - c)) (orthant ι) := by
    simp_rw [mul_sub]
    exact hia.sub (h₀.finite.mul_const c)
  have hib' : Integrable (fun y => ρ y * (B y + c)) (orthant ι) := by
    simp_rw [mul_add]
    exact hib.add (h.finite.mul_const c)
  obtain ⟨f, hf, pf, fi, lf, mf⟩ := tangent_test (A := fun x => A x - c) h₀
    (ha.sub continuous_const) hia'
  obtain ⟨g, hg, pg, gi, lg, mg⟩ := tangent_test (A := fun y => B y + c) h
    (hb.add continuous_const) hib'
  have hpl := orthant_prekopa_leindler ι f g τ (1/2) (by norm_num) (by norm_num)
    hf hg h₀.cont pf pg h₀.pos fi gi h₀.finite (by
      intro x y _ _
      rw [Real.rpow_def_of_pos (pf x), Real.rpow_def_of_pos (pg y), ← Real.exp_add]
      refine le_trans (Real.exp_le_exp.mpr ?_) (Real.exp_log (h₀.pos _)).le
      linarith only [hbound x y, lf x, lg y])
  simp_rw [mul_sub] at mf
  simp_rw [mul_add] at mg
  rw [integral_sub hia (h₀.finite.mul_const c), integral_mul_const, h₀.prob] at mf
  rw [integral_add hib (h.finite.mul_const c), integral_mul_const, h.prob] at mg
  rw [h₀.prob] at hpl
  by_contra! bad
  unfold c at mf mg
  have hf' : 1 < ∫ x, f x ∂orthant ι := by linarith only [bad, mf]
  have hg' : 1 < ∫ x, g x ∂orthant ι := by linarith only [bad, mg]
  exact hpl.not_gt (one_lt_mul_of_lt_of_le (Real.one_lt_rpow hf' (by norm_num))
    (Real.one_lt_rpow hg' (by norm_num)).le)

private def sqSum (x : ι → ℝ) := ∑ i, x i ^ 2
private def perturbation (D : Operator ι) (x : ι → ℝ) := ∑ i, x i * D x i
private def regularQuad (d a : ℝ) (x : ι → ℝ) :=
  d * sqSum x + a * (∑ i, x i) ^ 2

private theorem log_density (D : Operator ι) {x : ι → ℝ}
    (hm : 0 < mass (gram D d a) K) :
    Real.log (density (gram D d a) K x) =
      -(regularQuad d a x + perturbation D x) / (2*K) - Real.log (mass (gram D d a) K) := by
  unfold density weight
  rw [Real.log_div (Real.exp_pos _).ne' hm.ne', Real.log_exp]
  have he : (∑ i, x i * gram D d a x i) = regularQuad d a x + perturbation D x := by
    unfold regularQuad sqSum perturbation
    rw [show a * (∑ i, x i)^2 = (a * ∑ i, x i) * ∑ i, x i by ring,
      Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold gram; ring
  rw [he]

private theorem log_regular {x : ι → ℝ} (hm : 0 < mass (gram (0 : Operator ι) d a) K) :
    Real.log (density (gram (0 : Operator ι) d a) K x) =
      -regularQuad d a x / (2*K) - Real.log (mass (gram (0 : Operator ι) d a) K) := by
  rw [log_density 0 hm]
  simp [perturbation]

private theorem log_ratio {x : ι → ℝ} (hm : 0 < mass (gram D d a) K)
    (hm₀ : 0 < mass (gram (0 : Operator ι) d a) K) :
    Real.log (density (gram D d a) K x / density (gram 0 d a) K x) =
      (Real.log (mass (gram (0 : Operator ι) d a) K) - Real.log (mass (gram D d a) K)) -
        perturbation D x / (2*K) := by
  have hp : 0 < density (gram D d a) K x := div_pos (Real.exp_pos _) hm
  have hp₀ : 0 < density (gram (0 : Operator ι) d a) K x := div_pos (Real.exp_pos _) hm₀
  rw [Real.log_div hp.ne' hp₀.ne', log_density D hm, log_regular hm₀]
  ring

/-- A finite quadratic upper bound is needed only to select an interpolation
parameter. Its value plays no role in the final entropy coefficient. -/
private theorem perturbation_bound (D : Operator ι) :
    ∃ C : ℝ, ∀ x, |perturbation D x| ≤ C * sqSum x := by
  let L := LinearMap.toContinuousLinearMap D
  refine ⟨(Fintype.card ι : ℝ) * ‖L‖, fun x => ?_⟩
  have h0 : 0 ≤ sqSum x := sum_nonneg fun _ _ => sq_nonneg _
  have hx : ‖x‖ ≤ Real.sqrt (sqSum x) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    apply Real.le_sqrt_of_sq_le
    rw [Real.norm_eq_abs, sq_abs]
    exact single_le_sum (fun j _ => sq_nonneg (x j)) (mem_univ i)
  have hd : ‖D x‖ ≤ ‖L‖ * Real.sqrt (sqSum x) := (L.le_opNorm x).trans
    (mul_le_mul_of_nonneg_left hx (norm_nonneg L))
  calc
    |perturbation D x| ≤ ∑ i, |x i * D x i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, ‖L‖ * sqSum x := by
      apply sum_le_sum
      intro i _
      rw [abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
      refine (mul_le_mul ((norm_le_pi_norm x i).trans hx) ((norm_le_pi_norm (D x) i).trans hd)
        (norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
      rw [mul_left_comm, Real.mul_self_sqrt h0]
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_assoc]

/-- Integrability of the actual relative log density follows from the
signed orthant envelope, even without a full-space spectral lower bound. -/
private theorem log_ratio_integrable {ρ : (ι → ℝ) → ℝ} {E : ℝ}
    (h : Law ρ (LinearMap.id : Operator ι) E)
    (hm : 0 < mass (gram D d a) K) (hm₀ : 0 < mass (gram (0 : Operator ι) d a) K) :
    Integrable (fun x => ρ x *
      Real.log (density (gram D d a) K x / density (gram 0 d a) K x)) (orthant ι) := by
  obtain ⟨C, hC⟩ := perturbation_bound D
  have hi : Integrable (fun x => perturbation D x * ρ x) (orthant ι) := by
    have hq : Continuous (perturbation D) := continuous_finsetSum univ fun i _ =>
      (continuous_apply i).mul ((continuous_apply i).comp D.continuous_of_finiteDimensional)
    refine (h.second.const_mul C).mono' (hq.mul h.cont).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (h.pos x)]
    exact (mul_le_mul_of_nonneg_right (hC x) (h.pos x).le).trans_eq (mul_assoc _ _ _)
  let b := Real.log (mass (gram (0 : Operator ι) d a) K) - Real.log (mass (gram D d a) K)
  refine (h.finite.const_mul b |>.sub (hi.div_const (2*K))).congr ?_
  filter_upwards with x
  change b * ρ x - perturbation D x * ρ x / (2*K) = _
  rw [log_ratio hm hm₀]
  unfold b
  ring

theorem entropy_integrable (hM : Signed (gram D d a) K) (hK : 0 < K)
    (hn : 0 < (Fintype.card ι : ℝ)) (hd : 0 ≤ d) (hk : d + (Fintype.card ι : ℝ)*a = K) :
    Integrable (fun x => density (gram D d a) K x *
      Real.log (density (gram D d a) K x / density (gram 0 d a) K x)) (orthant ι) :=
  log_ratio_integrable (density_law hM (gram_continuous D d a) hK hn LinearMap.id)
    (mass_pos hM (gram_continuous D d a) hK hn)
    (mass_pos (regular_signed hd hk) (gram_continuous 0 d a) hK hn)

private theorem regular_combo (x y : ι → ℝ) (t d a : ℝ) :
    regularQuad d a ((1-t) • x + t • y) =
      (1-t) * regularQuad d a x + t * regularQuad d a y -
      t * (1-t) * regularQuad d a (y-x) := by
  have he : sqSum ((1-t) • x + t • y) = (1-t) * sqSum x + t * sqSum y -
      t * (1-t) * sqSum (y-x) := by
    simp only [sqSum, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      Finset.mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  unfold regularQuad
  rw [he]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, sum_add_distrib,
    sum_sub_distrib, ← Finset.mul_sum]
  ring

private theorem midpoint_cost (symm : SymmetricDeformation D) (hd : 0 < d) (ha : 0 ≤ a)
    (x y : ι → ℝ) :
    d * (perturbation D x - perturbation D y) ≤
      d * regularQuad d a (y-x)/2 + deformationSq D x + deformationSq D y := by
  have h : d * (perturbation D x - perturbation D y) ≤
      d^2 * sqSum (y-x)/2 + deformationSq D x + deformationSq D y := by
    have e : perturbation D x - perturbation D y =
        ∑ i, (x i - y i) * (D x i + D y i) := by
      simp only [perturbation, sub_mul, mul_add, sum_sub_distrib, sum_add_distrib]
      rw [symm x y]
      ring
    rw [e]
    simp only [sqSum, deformationSq, Pi.sub_apply, Finset.mul_sum, Finset.sum_div,
      ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    linarith only [sq_nonneg (d*(x i-y i) - (D x i + D y i)), sq_nonneg (D x i-D y i)]
  unfold regularQuad
  linarith only [h, mul_nonneg (mul_nonneg hd.le ha) (sq_nonneg (∑ i, (y-x) i))]

/-- Reverse entropy from midpoint interpolation. Unlike the forward estimate,
this needs no small-time limit or transport map. -/
theorem gaussian_reverse_entropy
    (hM : Signed (gram D d a) K) (symm : SymmetricDeformation D)
    (hn : 0 < (Fintype.card ι : ℝ)) (hK : 0 < K)
    (hd : 0 < d) (ha : 0 ≤ a) (hk : d + (Fintype.card ι : ℝ)*a = K) :
    let ρ := density (gram D d a) K
    let τ := density (gram (0 : Operator ι) d a) K
    2*K*d * (∫ x, τ x * Real.log (τ x / ρ x) ∂orthant ι) ≤
      energy (gram D d a) K D + energy (gram 0 d a) K D := by
  intro ρ τ
  have h := density_law hM (gram_continuous D d a) hK hn D
  have hm := mass_pos hM (gram_continuous D d a) hK hn
  have hr := regular_signed hd.le hk
  have h₀ := density_law hr (gram_continuous 0 d a) hK hn D
  have hm₀ := mass_pos hr (gram_continuous 0 d a) hK hn
  have hi := log_ratio_integrable (density_law hr (gram_continuous 0 d a) hK hn LinearMap.id) hm hm₀
  let A := fun x => -Real.log (ρ x / τ x) - deformationSq D x / (2*K*d)
  let B := fun x => -(deformationSq D x / (2*K*d))
  have hA : Continuous A := by
    have hc : Continuous (fun x => ρ x / τ x) := h.cont.div h₀.cont fun x => (h₀.pos x).ne'
    exact (hc.log fun x => (div_pos (h.pos x) (h₀.pos x)).ne').neg.sub
      ((deformationSq_continuous D).div_const _)
  have hB : Continuous B := ((deformationSq_continuous D).div_const _).neg
  have ea (x) : τ x * A x = -(τ x * Real.log (ρ x / τ x)) -
      deformationSq D x * τ x / (2*K*d) := by unfold A; ring
  have eb (y) : ρ y * B y = -(deformationSq D y * ρ y / (2*K*d)) := by unfold B; ring
  have ia : Integrable (fun x => τ x * A x) (orthant ι) := by
    simp only [ea]
    exact hi.neg.sub (h₀.second.div_const _)
  have ib : Integrable (fun x => ρ x * B x) (orthant ι) := by
    simp only [eb]
    exact (h.second.div_const _).neg
  have hmid := midpoint_defect h h₀ hA hB ia ib (by
    intro x y
    unfold A B ρ τ
    rw [log_ratio hm hm₀, log_regular hm₀, log_density D hm, log_regular hm₀, regular_combo]
    field_simp
    linarith only [midpoint_cost symm hd ha x y])
  have e (x) : τ x * Real.log (τ x / ρ x) = -(τ x * Real.log (ρ x / τ x)) := by
    rw [← inv_div, Real.log_inv, mul_neg]
  change (∫ x, τ x * A x ∂orthant ι) + (∫ y, ρ y * B y ∂orthant ι) ≤ 0 at hmid
  simp only [ea, eb] at hmid
  simp only [e]
  unfold τ ρ at hmid ⊢
  have hneg : Integrable (fun x => -(density (gram (0 : Operator ι) d a) K x *
      Real.log (density (gram D d a) K x / density (gram 0 d a) K x))) (orthant ι) := hi.neg
  rw [integral_sub hneg (h₀.second.div_const _), integral_neg (f := fun y =>
    deformationSq D y * density (gram D d a) K y / (2*K*d)), integral_div, integral_div,
    h.value, h₀.value] at hmid
  rw [mul_comm, ← le_div_iff₀ (show 0 < 2*K*d by positivity), add_div]
  linarith only [hmid]

private theorem perturbation_combo (symm : SymmetricDeformation D) (x y : ι → ℝ) (t : ℝ) :
    perturbation D ((1-t) • x + t • y) =
      perturbation D x + 2*t * (∑ i, (y-x) i * D x i) + t^2 * perturbation D (y-x) := by
  have he (u : ι → ℝ) : perturbation D (x + t • u) =
      perturbation D x + t * (∑ i, u i * D x i) + t * (∑ i, x i * D u i) +
        t^2 * perturbation D u := by
    simp only [perturbation, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [show (1-t) • x + t • y = x + t • (y-x) by
      rw [sub_smul, one_smul, smul_sub]; abel,
    he, symm x (y-x)]
  ring

/-- Choose any positive curvature strictly below d. An arbitrarily small
positive step leaves at least this much curvature after subtracting tD. -/
private theorem residual_curvature (D : Operator ι) {e : ℝ} (he : e < d) (ha : 0 ≤ a) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ u, e * sqSum u ≤
      (1-t) * regularQuad d a u - t * perturbation D u := by
  obtain ⟨C, hC⟩ := perturbation_bound D
  have hcont : Continuous (fun t : ℝ => (1-t)*d - t*C) :=
    ((continuous_const.sub continuous_id).mul continuous_const).sub (continuous_id.mul continuous_const)
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), e < (1-t)*d - t*C :=
    continuousAt_const.eventually_lt hcont.continuousAt (by simpa using he)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, ht', hcurv⟩ :=
    (hpos.and (((eventually_lt_nhds zero_lt_one).and hnear).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨t, ht, ht', fun u => ?_⟩
  have hs : 0 ≤ sqSum u := sum_nonneg fun _ _ => sq_nonneg _
  unfold regularQuad
  linarith only [mul_le_mul_of_nonneg_right hcurv.le hs,
    mul_nonneg (sub_nonneg.mpr ht'.le) (mul_nonneg ha (sq_nonneg (∑ i, u i))),
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hC u)) ht.le]

private theorem complete_defect {e t : ℝ} (he : 0 < e)
    (hcurv : ∀ u, e * sqSum u ≤ (1-t) * regularQuad d a u - t * perturbation D u)
    (x u : ι → ℝ) :
    0 ≤ e * ((1-t) * regularQuad d a u - t * perturbation D u -
      2 * (∑ i, u i * D x i)) + deformationSq D x := by
  have hs : 0 ≤ e^2 * sqSum u - 2*e * (∑ i, u i * D x i) + deformationSq D x := by
    simp only [sqSum, deformationSq, Finset.mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_nonneg fun i _ => by linarith only [sq_nonneg (e * u i - D x i)]
  linarith only [hs, mul_le_mul_of_nonneg_left (hcurv u) he.le]

private theorem interpolate_scalar {K e t r s R p P m m₀ X b : ℝ}
    (hk : 0 < K) (he : 0 < e) (ht : 0 < t)
    (hc : 0 ≤ e * ((1-t)*R - t*P - 2*b) + X) :
    (1-t) * (-(r+p)/(2*K) - m) + t * (-s/(2*K) - m₀) +
        t * (m₀ - m - p/(2*K) - X/(2*K*e)) ≤
      -((1-t)*r + t*s - t*(1-t)*R + (p + 2*t*b + t^2*P))/(2*K) - m := by
  field_simp
  linarith only [mul_nonneg ht.le hc]

private theorem gaussian_interpolation (symm : SymmetricDeformation D) {e t : ℝ}
    (hK : 0 < K) (he : 0 < e) (ht : 0 < t)
    (hm : 0 < mass (gram D d a) K) (hm₀ : 0 < mass (gram (0 : Operator ι) d a) K)
    (hcurv : ∀ u, e * sqSum u ≤ (1-t) * regularQuad d a u - t * perturbation D u)
    (x y : ι → ℝ) :
    let ρ := density (gram D d a) K
    let τ := density (gram (0 : Operator ι) d a) K
    (1-t) * Real.log (ρ x) + t * Real.log (τ y) +
      t * (Real.log (ρ x / τ x) - deformationSq D x / (2*K*e)) ≤
      Real.log (ρ ((1-t) • x + t • y)) := by
  dsimp only
  rw [log_ratio hm hm₀, log_density D hm, log_regular hm₀, log_density D hm,
    regular_combo, perturbation_combo symm]
  exact interpolate_scalar hK he ht (complete_defect he hcurv x (y-x))

/-- Sharp forward relative entropy of the normalized orthant laws. The
regular Gaussian supplies curvature d/K. Neither equipartition, a bound
on the normalizing constants, nor any closeness to the regular Gram
is assumed. -/
theorem gaussian_forward_entropy
    (hM : Signed (gram D d a) K) (symm : SymmetricDeformation D)
    (hn : 0 < (Fintype.card ι : ℝ)) (hK : 0 < K)
    (hd : 0 < d) (ha : 0 ≤ a) (hk : d + (Fintype.card ι : ℝ)*a = K) :
    ForwardEntropy (density (gram D d a) K) (density (gram 0 d a) K) K d
      (energy (gram D d a) K D) := by
  let ρ := density (gram D d a) K
  let τ := density (gram (0 : Operator ι) d a) K
  let Ent := ∫ x, ρ x * Real.log (ρ x / τ x) ∂orthant ι
  let E := energy (gram D d a) K D
  have h := density_law hM (gram_continuous D d a) hK hn D
  have hm := mass_pos hM (gram_continuous D d a) hK hn
  have hreg := regular_signed hd.le hk
  have h₀ := density_law hreg (gram_continuous 0 d a) hK hn D
  have hm₀ := mass_pos hreg (gram_continuous 0 d a) hK hn
  have hi := entropy_integrable hM hK hn hd.le hk
  refine ⟨hi, ?_⟩
  have hlim : Tendsto (fun e : ℝ => 2*K*e * Ent) (𝓝[<] d) (𝓝 (2*K*d * Ent)) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_const.mul continuous_id).mul continuous_const).continuousAt
  apply le_of_tendsto hlim
  have hleft : ∀ᶠ e : ℝ in 𝓝[<] d, e < d := self_mem_nhdsWithin
  filter_upwards [hleft, (eventually_gt_nhds hd).filter_mono nhdsWithin_le_nhds] with e hed he
  obtain ⟨t, ht, ht', hcurv⟩ := residual_curvature D hed ha
  let A := fun x => Real.log (ρ x / τ x) - deformationSq D x / (2*K*e)
  have hA : Continuous A := by
    have hc : Continuous (fun x => ρ x / τ x) := h.cont.div h₀.cont fun x => (h₀.pos x).ne'
    exact (hc.log fun x => (div_pos (h.pos x) (h₀.pos x)).ne').sub
      ((deformationSq_continuous D).div_const _)
  have heq (x) : ρ x * A x = ρ x * Real.log (ρ x / τ x) - deformationSq D x * ρ x / (2*K*e) := by
    unfold A
    ring
  have hiA : Integrable (fun x => ρ x * A x) (orthant ι) := by
    simp only [heq]
    exact hi.sub (h.second.div_const _)
  have hdef := mean_defect h h₀ hA hiA ht ht'
    (gaussian_interpolation symm hK he ht hm hm₀ hcurv)
  change (∫ x, ρ x * A x ∂orthant ι) ≤ 0 at hdef
  simp only [heq] at hdef
  rw [integral_sub hi (h.second.div_const _), integral_div, h.value] at hdef
  change Ent - E / (2*K*e) ≤ 0 at hdef
  exact (mul_comm _ _).le.trans ((le_div_iff₀ (show 0 < 2*K*e by positivity)).mp
    (sub_nonpos.mp hdef))

section Chamber

open Module
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    {B : Basis (Fin n) ℝ E} {r : ℝ} {R : Band}

/-- Deformation of an actual fan chamber, in the coordinates used in
`basisForm`. No matrix symmetry assumption is required at this interface. -/
def chamberDeformation (B : Basis (Fin n) ℝ E) (d a : ℝ) : Operator (Fin n) where
  toFun x i := ⟪B i, B.equivFun.symm x⟫ - d*x i - a * ∑ j, x j
  map_add' x y := by
    funext i
    simp only [map_add, inner_add_right, Pi.add_apply, sum_add_distrib]
    ring
  map_smul' t x := by
    funext i
    simp only [map_smul, real_inner_smul_right, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, ← Finset.mul_sum]
    ring

theorem chamber_gram (B : Basis (Fin n) ℝ E) (d a : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    gram (chamberDeformation B d a) d a x i = ⟪B i, B.equivFun.symm x⟫ := by
  simp only [gram, chamberDeformation, LinearMap.coe_mk, AddHom.coe_mk]
  ring

private theorem chamber_pairing (B : Basis (Fin n) ℝ E) (x y : Fin n → ℝ) :
    (∑ i, x i * ⟪B i, B.equivFun.symm y⟫) = ⟪B.equivFun.symm x, B.equivFun.symm y⟫ := by
  rw [Basis.equivFun_symm_apply B x, sum_inner]
  simp only [real_inner_smul_left]

theorem chamber_signed (hs : SignedCondition B r) (hK : K = n * Real.cos r ^ 2) (d a : ℝ) :
    Signed (gram (chamberDeformation B d a) d a) K := by
  intro x
  simp only [chamber_gram, chamber_pairing, real_inner_self_eq_norm_sq, Fintype.card_fin, hK]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hs x) (by positivity)

theorem chamber_symmetric (B : Basis (Fin n) ℝ E) (d a : ℝ) :
    SymmetricDeformation (chamberDeformation B d a) := by
  intro x y
  have he (p q : Fin n → ℝ) : (∑ i, p i * chamberDeformation B d a q i) =
      ⟪B.equivFun.symm p, B.equivFun.symm q⟫ - d * (∑ i, p i * q i) -
        (∑ i, p i) * (a * ∑ j, q j) := by
    rw [← chamber_pairing, Finset.mul_sum, Finset.sum_mul, ← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    simp only [chamberDeformation, LinearMap.coe_mk, AddHom.coe_mk]
    ring
  rw [he, he, real_inner_comm (B.equivFun.symm x) (B.equivFun.symm y),
    show (∑ i, y i * x i) = ∑ i, x i * y i from sum_congr rfl fun _ _ => mul_comm _ _]
  ring

theorem chamber_nonregular (hne : ¬ RegularChamber B K) (hn : 1 < (n : ℝ)) :
    let d := regularD n K
    let a := regularA n K
    gram (chamberDeformation B d a) d a ≠ gram 0 d a := by
  intro d a he
  have hda : d + a = 1 := by
    have hd := sub_pos.mpr hn
    unfold d a regularD regularA
    field_simp
    ring
  apply hne
  intro i j
  have hij := chamber_gram B d a (B.equivFun (B j)) i
  rw [he, LinearEquiv.symm_apply_apply] at hij
  rw [← hij]
  have hsum : (∑ k, B.equivFun (B j) k) = 1 := by simp [Basis.equivFun_self]
  rw [gram, hsum, Basis.equivFun_self]
  by_cases h : i = j
  · simpa [h] using hda
  · simp [h, Ne.symm h, a, regularA]

/-- Forward entropy at a chamber in any of the angular rectangles. -/
theorem chamber_forward_entropy
    (hr : R.Covers n K) (hs : SignedCondition B r) (hK : K = n * Real.cos r ^ 2) :
    let d := regularD n K
    let a := regularA n K
    let D := chamberDeformation B d a
    ForwardEntropy (density (gram D d a) K) (density (gram 0 d a) K) K d
      (energy (gram D d a) K D) := by
  obtain ⟨hn, hk, _, hd, _, _, he⟩ := hr.bounds
  refine gaussian_forward_entropy (chamber_signed hs hK _ _) (chamber_symmetric _ _ _)
    ?_ ?_ ?_ ?_ ?_
  · rw [Fintype.card_fin]; linarith only [hn]
  · linarith only [hk]
  · linarith only [hd]
  · exact div_nonneg (by linarith only [hk]) (by linarith only [hn])
  · rwa [Fintype.card_fin]

/-- Apply `strict_price_of_nonregular` to a concrete chamber. Signedness,
nonregularity and the parameters now come directly from the hypotheses of
the local comparison. The only probability estimates left here are the
radial/conditional identities, the log-concave marginal moment inequalities,
and the pre-absorption transport estimates, in addition to the scalar tests. -/
theorem strict_price_of_chamber
    (hr : R.Covers n K) (hsigned : SignedCondition B r) (hK : K = n * Real.cos r ^ 2)
    (hne : ¬ RegularChamber B K) {ℓ β u σ S₀ F f₀ S slope shift B₀ L η : ℝ}
    {b₀ x₀ fStar p₀ b x f p P v j j₀ ξ : Fin n → ℝ} :
    let d := regularD n K
    let a := regularA n K
    let D := chamberDeformation B d a
    let ρ := density (gram D d a) K
    let τ := density (gram (0 : Operator (Fin n)) d a) K
    let q₂ := energy (gram D d a) K D
    Centroid (gram D d a) K ℓ β u σ b x f p →
    Centroid (gram (0 : Operator (Fin n)) d a) K ℓ β u σ b₀ x₀ fStar p₀ →
    u ≤ 1/5 → σ ≤ 1 → n * (1 - f₀) ≤ R.row.center → |F - 1| ≤ eps →
    (∑ i, fStar i) = n * (F - f₀) → n * S₀ = ∑ i, b₀ i →
    (∫ w, τ w • w ∂orthant (Fin n)) = (σ * S₀) • (1 : Fin n → ℝ) →
    n * S = ∑ i, b i → 0 ≤ slope → slope * u ≤ R.row.slopeCost →
    R.row.intercept + slope * (S - ℓ) ≤ B₀ → |shift| ≤ eps →
    ConeMeans R p P v j →
    (∀ i, (∫ w, |D w i| * ρ w ∂orthant (Fin n)) = σ * v i) →
    (∀ i, SymmetricMoment ρ (fun w => D w i)) →
    Fourth ρ D q₂ → Fourth τ D (energy (gram 0 d a) K D) →
    (∀ i, ξ i - (B₀ + shift) + theta * D ξ i = j i + j₀ i) →
    Transport n K d σ (Real.sqrt q₂) (∑ i, D 1 i) L (∑ i, j₀ i ^ 2) η →
    (∑ i, f i) - n * (F - f₀) = (∑ i, P i) + L + ∑ i, D ξ i →
    (n : ℝ) * (F - f₀) < ∑ i, f i := by
  intro d a D ρ τ q₂ c c₀ hu hσ hf₀ hF hfStar hs₀ hm hs hslope hcost hsupport hshift
    cones hv hc hfour hfour₀ hid ht hprice
  have hlog := chamber_forward_entropy hr hsigned hK
  have hne' := chamber_nonregular hne (by linarith only [hr.bounds.1])
  have hM := chamber_signed hsigned hK d a
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin _
  have hresult := strict_price_of_nonregular (r := R) (by rwa [hcard])
    (by rw [hcard]) (by rw [hcard]) hM hne' c c₀ hu hσ
    (by rwa [hcard]) hF (by rwa [hcard]) (by rwa [hcard]) hm (by rwa [hcard])
    hslope hcost hsupport hshift cones hv hc hfour hfour₀ hlog hid
    (by rwa [hcard]) (by rwa [hcard])
  rwa [hcard] at hresult

end Chamber
end
end SphericalCovering.AngularLoss
