module

public import SignedThird

@[expose] public section
noncomputable section
namespace SphericalCovering.SignedSmoothing
open MeasureTheory AngularLoss Real Filter Topology

/-- It suffices to test the comparison on strictly positive continuous
log-concave densities on the entire real line. -/
def DensityBound : Prop := ∀ f : ℝ → ℝ, Continuous f → (∀ x, 0 < f x) →
  ConcaveOn ℝ Set.univ (fun x => Real.log (f x)) → (∫ x, f x) = 1 →
  Integrable (fun x => |x|^3 * f x) →
  (∫ x, |x|^3 * f x) ≤ 2.67 * (Real.sqrt (∫ x, x^2 * f x))^3

private def G (x : ℝ) := exp (-(x^2))
private def Z := ∫ x, G x

private lemma G_pos (x : ℝ) : 0 < G x := exp_pos _

private lemma G_int : Integrable G := by
  unfold G
  simpa only [neg_one_mul] using integrable_exp_neg_mul_sq zero_lt_one

private lemma G_cube : Integrable (fun x => |x|^3 * G x) := by
  have h : Integrable (fun x : ℝ => x^3 * G x) := by
    simpa only [G,neg_one_mul,rpow_natCast] using
      integrable_rpow_mul_exp_neg_mul_sq zero_lt_one (show -1 < ((3 : ℕ) : ℝ) by norm_num)
  simpa only [abs_mul,abs_pow,abs_of_pos (G_pos _)] using h.abs

private lemma Z_pos : 0 < Z := by
  apply (integral_pos_iff_support_of_nonneg (fun x => (G_pos x).le) G_int).mpr
  have h : Function.support G = Set.univ := Set.eq_univ_of_forall fun x => (G_pos x).ne'
  rw [h]
  exact Measure.measure_univ_pos.mpr (NeZero.ne _)

private def bump (ε x y : ℝ) := G ((x-y)/ε)

private lemma bump_test (ε x : ℝ) : PLTest (bump ε x) := by
  refine ⟨by unfold bump G; fun_prop,fun _ => G_pos _,fun _ => ?_⟩
  exact exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))

private lemma joint (ε x y a b t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    bump ε x a ^ (1-t) * bump ε y b ^ t ≤ bump ε ((1-t)*x+t*y) ((1-t)*a+t*b) := by
  have h : (((1-t)*x+t*y)-((1-t)*a+t*b))/ε = (1-t)*((x-a)/ε) + t*((y-b)/ε) := by ring
  rw [rpow_def_of_pos ((bump_test ε x).pos a),rpow_def_of_pos ((bump_test ε y).pos b),← exp_add]
  unfold bump G
  rw [h,log_exp,log_exp,exp_le_exp]
  linear_combination mul_nonneg (mul_nonneg ht.le (sub_nonneg.mpr ht'.le))
    (sq_nonneg ((x-a)/ε-(y-b)/ε))

private def raw (μ : Measure ℝ) (ε x : ℝ) := ∫ y, bump ε x y ∂μ
private def smooth (μ : Measure ℝ) (ε x : ℝ) := raw μ ε x / (ε*Z)

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {ε : ℝ}

private lemma raw_cont (ε : ℝ) : Continuous (raw μ ε) := by
  apply continuous_of_dominated (F := bump ε) (bound := fun _ => (1:ℝ))
  · exact fun x => (bump_test ε x).cont.aestronglyMeasurable
  · intro x
    filter_upwards with y
    rw [Real.norm_of_nonneg ((bump_test ε x).pos y).le]
    exact (bump_test ε x).upper y
  · exact integrable_const _
  exact Eventually.of_forall fun _ => by unfold bump G; fun_prop

private lemma raw_pos (ε x : ℝ) : 0 < raw μ ε x := by
  have h := bump_test ε x
  have hi : Integrable (bump ε x) μ := Integrable.of_bound h.cont.aestronglyMeasurable 1
    (Eventually.of_forall fun y => by rw [Real.norm_of_nonneg (h.pos y).le]; exact h.upper y)
  apply (integral_pos_iff_support_of_nonneg (fun y => (h.pos y).le) hi).mpr
  have he : Function.support (bump ε x) = Set.univ := Set.eq_univ_of_forall fun y => (h.pos y).ne'
  rw [he,measure_univ]
  exact zero_lt_one

private lemma smooth_concave (hμ : ScalarLogConcave μ) (hε : 0 < ε) :
    ConcaveOn ℝ Set.univ (fun x => log (smooth μ ε x)) := by
  refine concaveOn_iff_forall_pos.mpr ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  have hb' : b < 1 := by linarith
  have hp := hμ _ _ _ b hb hb' (bump_test ε x) (bump_test ε y)
    (bump_test ε ((1-b)*x+b*y)) (fun u v => joint ε x y u v b hb hb')
  change raw μ ε x ^ (1-b) * raw μ ε y ^ b ≤ raw μ ε ((1-b)*x+b*y) at hp
  rw [rpow_def_of_pos (raw_pos ε x),rpow_def_of_pos (raw_pos ε y),← exp_add,
    ← le_log_iff_exp_le (raw_pos ε _),show 1-b = a by linarith] at hp
  have he (z) : log (smooth μ ε z) = log (raw μ ε z) - log (ε*Z) :=
    log_div (raw_pos ε z).ne' (mul_pos hε Z_pos).ne'
  simp only [smul_eq_mul,he]
  linarith only [hp,congrArg (fun u => u*log (ε*Z)) hab]

/-- After rescaling, moments are expectations of `|X+εY|^k` on one
fixed product measure, including at ε = 0. -/
private def shifted (k : ℕ) (ε : ℝ) (p : ℝ × ℝ) := |p.1+ε*p.2|^k * G p.2
private def moment (μ : Measure ℝ) (k : ℕ) (ε : ℝ) :=
  (∫ p, shifted k ε p ∂μ.prod volume) / Z
private def major (p : ℝ × ℝ) := (1+4*|p.1|^3)*G p.2 + 4*(|p.2|^3*G p.2)

private lemma major_int (hi : Integrable (fun x => |x|^3) μ) : Integrable major (μ.prod volume) := by
  have h₁ := ((integrable_const (1:ℝ)).add (hi.const_mul 4)).mul_prod G_int
  have h₂ := (integrable_const (μ := μ) (4:ℝ)).mul_prod G_cube
  exact h₁.add h₂

private lemma major_le {k : ℕ} (hk : k ≤ 3) (hε : |ε| ≤ 1) (p : ℝ × ℝ) :
    ‖shifted k ε p‖ ≤ major p := by
  have h₁ : |p.1+ε*p.2| ≤ |p.1|+|p.2| := by
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hε
  have h₂ : |p.1+ε*p.2|^k ≤ 1+(|p.1|+|p.2|)^3 := by
    by_cases h : |p.1+ε*p.2| ≤ 1
    · exact (pow_le_one₀ (abs_nonneg _) h).trans (le_add_of_nonneg_right (by positivity))
    exact (pow_le_pow_right₀ (le_of_not_ge h) hk).trans
      ((pow_le_pow_left₀ (abs_nonneg _) h₁ 3).trans (le_add_of_nonneg_left zero_le_one))
  have h₃ : |p.1+ε*p.2|^k ≤ 1+4*|p.1|^3+4*|p.2|^3 := by
    linarith only [h₂,mul_nonneg (add_nonneg (abs_nonneg p.1) (abs_nonneg p.2))
      (sq_nonneg (|p.1|-|p.2|))]
  unfold shifted major
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (G_pos _).le)]
  linarith only [mul_le_mul_of_nonneg_right h₃ (G_pos p.2).le]

private lemma shifted_cont (k : ℕ) (ε : ℝ) : Continuous (shifted k ε) := by
  unfold shifted G
  fun_prop

private lemma shifted_int (hi : Integrable (fun x => |x|^3) μ) {k : ℕ} (hk : k ≤ 3)
    (hε : |ε| ≤ 1) : Integrable (shifted k ε) (μ.prod volume) :=
  (major_int hi).mono' (shifted_cont _ _).aestronglyMeasurable (Eventually.of_forall (major_le hk hε))

private lemma moment_cont (hi : Integrable (fun x => |x|^3) μ) {k : ℕ} (hk : k ≤ 3) :
    ContinuousAt (moment μ k) 0 := by
  apply ContinuousAt.div_const
  refine continuousAt_of_dominated (F := shifted k) (bound := major) ?_ ?_ (major_int hi) ?_
  · exact Eventually.of_forall fun ε => (shifted_cont k ε).aestronglyMeasurable
  · filter_upwards [continuous_abs.continuousAt.eventually
      (eventually_lt_nhds (by norm_num : |(0:ℝ)| < 1))] with ε hε
    exact Eventually.of_forall (major_le hk hε.le)
  exact Eventually.of_forall fun p => by unfold shifted; fun_prop

private lemma moment_zero (hi : Integrable (fun x => |x|^3) μ) {k : ℕ} (hk : k ≤ 3) :
    moment μ k 0 = ∫ x, |x|^k ∂μ := by
  rw [moment,integral_prod _ (shifted_int hi hk (by norm_num : |(0:ℝ)| ≤ 1))]
  simp only [shifted,zero_mul,add_zero,integral_const_mul,integral_mul_const]
  exact mul_div_cancel_right₀ _ Z_pos.ne'

/-- Fubini after the affine change in each Gaussian fibre. -/
private lemma smooth_moment (hi : Integrable (fun x => |x|^3) μ) {k : ℕ} (hk : k ≤ 3)
    (hε : 0 < ε) (hε' : ε ≤ 1) :
    Integrable (fun x => |x|^k * smooth μ ε x) ∧
    (∫ x, |x|^k * smooth μ ε x) = moment μ k ε := by
  let U := fun p : ℝ × ℝ => |p.2|^k * bump ε p.2 p.1
  have hV := shifted_int hi hk (show |ε| ≤ 1 by rwa [abs_of_pos hε])
  have he (y x : ℝ) : U (y,x) = shifted k ε (y,(x-y)/ε) := by
    unfold U shifted bump
    dsimp only
    rw [mul_div_cancel₀ _ hε.ne',add_sub_cancel]
  have scale (y : ℝ) : (∫ x, U (y,x)) = ε * ∫ z, shifted k ε (y,z) := by
    simp_rw [he]
    rw [integral_sub_right_eq_self (fun x => shifted k ε (y,x/ε)) y,
      Measure.integral_comp_div (fun z => shifted k ε (y,z)) ε,abs_of_pos hε,smul_eq_mul]
  have hU : Integrable U (μ.prod volume) := by
    apply (integrable_prod_iff (show Continuous U by unfold U bump G; fun_prop).aestronglyMeasurable).mpr
    constructor
    · filter_upwards [hV.prod_right_ae] with y hy
      simp_rw [he]
      exact (hy.comp_div hε.ne').comp_sub_right y
    have hn (y x : ℝ) : ‖U (y,x)‖ = U (y,x) :=
      Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _) (G_pos _).le)
    simp_rw [hn,scale]
    exact hV.integral_prod_left.const_mul ε
  have hf (x : ℝ) : |x|^k * smooth μ ε x = (∫ y, U (y,x) ∂μ)/(ε*Z) := by
    dsimp only [smooth,raw,U]
    rw [integral_const_mul,mul_div_assoc]
  simp_rw [hf]
  refine ⟨hU.integral_prod_right.div_const _,?_⟩
  rw [integral_div,← integral_prod_symm U hU,integral_prod U hU,moment,integral_prod _ hV]
  simp_rw [scale,integral_const_mul]
  exact mul_div_mul_left _ _ hε.ne'

/-- The comparison for smooth densities passes to all scalar PL laws,
including atoms; the mollifier never requires the original law to have a density. -/
theorem scalar (h : DensityBound) : SignedThird.ScalarBound := by
  intro μ hp hμ
  by_cases hi : Integrable (fun x => |x|^3) μ
  · have h₂ := moment_cont hi (by decide : 2 ≤ 3)
    have h₃ := moment_cont hi (le_refl 3)
    have hlim : moment μ 3 0 ≤ 2.67 * (√(moment μ 2 0))^3 := by
      refine le_of_tendsto_of_tendsto (h₃.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
        ((tendsto_const_nhds.mul (h₂.tendsto.sqrt.pow 3)).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin,
        (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds] with ε hε hε'
      have he : 0 < ε := hε
      have h₀ := (smooth_moment hi (by decide : 0 ≤ 3) he hε'.le).2
      have hn : (∫ x, smooth μ ε x) = 1 := by
        have hzero : moment μ 0 ε = moment μ 0 0 := by simp [moment,shifted]
        rw [hzero,moment_zero hi (by decide : 0 ≤ 3)] at h₀
        simpa only [pow_zero,one_mul,integral_const,probReal_univ,one_smul] using h₀
      obtain ⟨hi₃,he₃⟩ := smooth_moment hi (le_refl 3) he hε'.le
      have he₂ := (smooth_moment hi (by decide : 2 ≤ 3) he hε'.le).2
      simp only [sq_abs] at he₂
      rw [← he₂,← he₃]
      exact h (smooth μ ε) ((raw_cont ε).div_const _) (fun x =>
        div_pos (raw_pos ε x) (mul_pos he Z_pos)) (smooth_concave hμ he) hn hi₃
    rw [moment_zero hi (le_refl 3),moment_zero hi (by decide : 2 ≤ 3)] at hlim
    simpa only [sq_abs] using hlim
  rw [integral_undef hi]
  positivity

end SphericalCovering.SignedSmoothing
