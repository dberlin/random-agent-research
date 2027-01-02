module

public import SignedMoments
public import SignedCross

@[expose] public section
noncomputable section
namespace SphericalCovering.SignedThird
open Module MeasureTheory ProbabilityTheory AngularLoss SignedSurvival SignedCross SignedIBP
open scoped ENNReal

/-- Scalar comparison only, independent of the cone, dimension, and pair. -/
def ScalarBound : Prop := ∀ μ : Measure ℝ, IsProbabilityMeasure μ → ScalarLogConcave μ →
  (∫ x, |x|^3 ∂μ) ≤ 2.67 * (Real.sqrt (∫ x, x^2 ∂μ))^3

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {B : Basis (Fin n) ℝ E} (hs : Signed (matrix B) 1)
include hs

lemma marginal (t d : ℝ) (i j : Fin n) :
    ScalarLogConcave ((law B).map (W B t d i j)) := by
  let L : Operator (Fin n) := {
    toFun := fun w _ => W B t d i j w
    map_add' := by
      intro x y
      funext k
      simp only [Pi.add_apply,W_eq,mul_add,Finset.sum_add_distrib]
    map_smul' := by
      intro r x
      funext k
      exact W_smul B t d i j r x }
  have hn : 0 < (Fintype.card (Fin n):ℝ) := by
    rw [Fintype.card_fin]; exact_mod_cast Nat.zero_lt_of_lt i.isLt
  exact gram_projection (A := chamberDeformation B 0 0) (d := 0) (a := 0) hs zero_lt_one hn L i

/-- The tangent inequality for the cubic is integrated against the squared radius.
No independence assertion for a conditioned Gaussian is required. -/
theorem radial (t d : ℝ) (i j : Fin n) :
    expect B (fun w => |W B t d i j (angularW (chamberDeformation B 0 0) 0 0 1 w)|^3) ≤
      expect B (fun w => |W B t d i j w|^3) := by
  let D := chamberDeformation B 0 0
  let X := W B t d i j
  let A := angularW D 0 0 1
  let F := fun w => |X (A w)|^3
  let ρ := AngularLoss.density (matrix B) 1
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hm : Signed (gram D 0 0) 1 := hs
  have hρ := density_law hm (gram_continuous _ _ _) zero_lt_one (by simpa using hn) D
  have hx := W_test B t d i j
  have hc : Continuous (fun w => |X w|^3) := hx.cont.abs.pow 3
  have hf : Measurable F := hc.measurable.comp
    ((measurable_const.div (gramQuadratic_continuous D 0 0).sqrt.measurable).smul measurable_id)
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Coeff n) (n:ℝ)).bddAbove_image hc.continuousOn
  have hi : Integrable (fun w => F w * ρ w) (orthant (Fin n)) := by
    refine (hρ.finite.const_mul C).mono' (hf.mul hρ.cont.measurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ici (a := (0 : Coeff n)))] with x h
    have ht : 0 < ρ x := hρ.pos x
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (show 0 ≤ F x by unfold F; positivity) ht.le)]
    apply mul_le_mul_of_nonneg_right _ (hρ.pos x).le
    exact hC ⟨A x, Metric.mem_closedBall.mpr (by
      rw [dist_zero_right]; exact angularW_norm_le hm hn zero_lt_one h), rfl⟩
  have hX : Integrable (fun x => |X x|^3 * ρ x) (orthant (Fin n)) := by
    have h := ((hx.mul hx).mul hx).integrable hs i
    refine h.abs.congr (Filter.Eventually.of_forall fun x => ?_)
    change |X x * X x * X x * ρ x| = |X x|^3 * ρ x
    have hpos : 0 < ρ x := hρ.pos x
    rw [abs_mul,abs_of_pos hpos,abs_mul,abs_mul]; ring
  obtain ⟨hr,he⟩ := orthant_radial_moment hm hn zero_lt_one hf
    (by intro w; unfold F; positivity) (by intro r hr w; unfold F A; rw [angularW_smul D 0 0 1 hr]) hi
  have h := integral_mono_ae (hr.const_mul 3) ((hi.add (hX.const_mul 2)).const_mul (n:ℝ)) (by
    filter_upwards [ae_restrict_mem (measurableSet_Ici (a := (0 : Coeff n)))] with x ho
    have heq : gramQuadratic D 0 0 x * |X (A x)|^2 = n*|X x|^2 := by
      rw [sq_abs,sq_abs]
      by_cases hz : x = 0
      · simp [hz,X,W,gramQuadratic,SignedSurvival.matrix,gram]
      have hq := angularW_quadratic hm hn zero_lt_one ho hz
      rw [angularW,gramQuadratic_smul,mul_one] at hq
      unfold X A
      rw [angularW,W_smul,mul_one,mul_pow,mul_left_comm,← mul_assoc,hq]
    change 3*(gramQuadratic D 0 0 x*(F x*ρ x)) ≤ n*(F x*ρ x + 2*(|X x|^3*ρ x))
    have hp : 0 < ρ x := hρ.pos x
    unfold F
    linear_combination 3 * |X (A x)| * ρ x * heq +
      (n:ℝ) * ρ x * (2 * |X x| + |X (A x)|) * sq_nonneg (|X x| - |X (A x)|))
  simp only [Pi.add_apply] at h
  rw [integral_const_mul,he,mul_one,integral_const_mul,integral_add hi (hX.const_mul 2),
    integral_const_mul] at h
  change (∫ x, F x * ρ x ∂orthant (Fin n)) ≤ ∫ x, |X x|^3 * ρ x ∂orthant (Fin n)
  apply le_of_mul_le_mul_left _ hn
  change 3*(n * ∫ x, F x * ρ x ∂orthant (Fin n)) ≤ _ at h
  linarith only [h]

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

theorem third (H : ScalarBound) (t a : ℝ) : SignedConditional.Third B t a := by
  rintro ⟨i,j⟩
  let X := W B t (1-a) i j
  have hm : Measurable X := (W_test B t (1-a) i j).cont.measurable
  have hp : IsProbabilityMeasure (law B) := law_prob hs i
  have hμ₀ : IsProbabilityMeasure ((law B).map X) := by
    constructor
    rw [Measure.map_apply hm MeasurableSet.univ]
    simp
  have h := H _ hμ₀ (marginal hs t (1-a) i j)
  rw [integral_map hm.aemeasurable (show Continuous (fun x : ℝ => |x|^3) by fun_prop).aestronglyMeasurable,
    integral_map hm.aemeasurable (show Continuous (fun x : ℝ => x^2) by fun_prop).aestronglyMeasurable,
    law_integral hs i,law_integral hs i] at h
  let f := fun w => |X (angularW (chamberDeformation B 0 0) 0 0 1 w)|^3
  have hc : Continuous (fun w => |X w|^3) := (W_test B t (1-a) i j).cont.abs.pow 3
  have hf : Measurable f := hc.measurable.comp ((measurable_const.div
    (gramQuadratic_continuous _ _ _).sqrt.measurable).smul measurable_id)
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hμ := (SignedCentroid.chamber_integral hs hn).1
  have he (x : E) : |SignedConditional.Y B t a i x - SignedConditional.Y B t a j x|^3 =
      f (B.equivFun x) := by unfold f X; rw [W_angular]
  simp only [SignedConditional.deviation,SignedScore.diff,second hs]
  simp_rw [he]
  rw [SignedConditional.law,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,
    ← Measure.real_def,(SignedCentroid.chamber_integral hs hn).2 f hf,inv_mul_cancel_left₀ hμ.ne']
  exact (radial hs t (1-a) i j).trans h

end SphericalCovering.SignedThird
