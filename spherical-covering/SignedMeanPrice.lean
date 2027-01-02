module

public import SignedTrace

@[expose] public section

/-! # Gaussian coefficient means from actual spherical row losses

A bounded rational primitive proves the normal-excess price directly by
integration by parts. Its denominator depends on the deleted row, which
is constant along the differentiated coordinate. This also permits the
Jensen tangent to be integrated on the whole orthant in one step. -/
noncomputable section
namespace SphericalCovering.SignedMeanPrice
open MeasureTheory Module Real Filter Set ProbabilityTheory AngularLoss SignedSurvival SignedIBP
  SignedConditional SignedTangent SignedCutoff SignedScore
open scoped RealInnerProductSpace Topology

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {B : Basis (Fin n) ℝ E} {a K t : ℝ} {p : SignedScore.Band}

private def price (x : ℝ) := √(4+(max x 0)^2)
private def g (r y : ℝ) := y/(r+|y|)
private def dg (r y : ℝ) := r/(r+|y|)^2

private lemma price_lb (x : ℝ) : 2 ≤ price x := by
  rw [price,le_sqrt (by norm_num) (by positivity)]
  linarith only [sq_nonneg (max x 0)]

private lemma price_pos (x : ℝ) : 0 < price x := lt_of_lt_of_le (by norm_num) (price_lb _)

private lemma deriv_g {r : ℝ} (hr : 0 < r) (y : ℝ) :
    HasDerivAt (g r) (dg r y) y := by
  rcases lt_trichotomy y 0 with h|rfl|h
  · have hd := (hasDerivAt_id' y).div ((hasDerivAt_id' y).neg.const_add r)
      (by simp only [Pi.neg_apply]; linarith)
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [gt_mem_nhds h] with x hx
      simp [g,abs_of_neg hx]
    · simp only [dg,abs_of_neg h,Pi.neg_apply]; ring
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have hc : ContinuousAt (fun x : ℝ => 1/(r+|x|)) 0 := by fun_prop (disch := positivity)
    rw [show dg r 0 = 1/(r+|(0:ℝ)|) by simp [dg]; field_simp]
    apply (hc.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : x ≠ 0 := hx
    simp only [g,smul_eq_mul,zero_add,zero_div,sub_zero]
    field_simp
  have hd := (hasDerivAt_id' y).div ((hasDerivAt_id' y).const_add r) (by positivity)
  refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds h] with x hx
    simp [g,abs_of_pos hx]
  · rw [dg,abs_of_pos h]; ring

/-- The threshold `x` can be negative. The choice `r² = 4 + x₊²`
ensures `x + 2/r ≤ r`, the only bound required for the primitive. -/
private lemma scalar (x y : ℝ) (hy : 0 ≤ y) :
    1/price x - y ≤ dg (price x) y - (x+y)*g (price x) y := by
  let r := price x
  have hr : 0 < r := price_pos x
  have he : r^2 = 4+(max x 0)^2 := sq_sqrt (by positivity)
  have hb : x*r+2 ≤ r^2 := by
    nlinarith only [he,sq_nonneg (r-max x 0),mul_le_mul_of_nonneg_right (le_max_left x 0) hr.le]
  rw [dg,g,abs_of_nonneg hy]
  change 1/r-y ≤ r/(r+y)^2-(x+y)*(y/(r+y))
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr hb) (mul_nonneg hy (add_nonneg hr.le hy)),sq_nonneg y]

private lemma tangent (x m : ℝ) (hm : 0 ≤ m) :
    3*m ≤ m^3*(4+(max x 0)^2)+2*(1/price x) := by
  have h := price_pos x
  rw [← show price x ^ 2 = 4+(max x 0)^2 from sq_sqrt (by positivity)]
  field_simp
  linarith only [mul_nonneg (sq_nonneg (m*price x-1)) (show 0 ≤ m*price x+2 by positivity)]

def threshold (B : Basis (Fin n) ℝ E) (i : Fin n) (w : Coeff n) := matrix B w i-w i

def cost (B : Basis (Fin n) ℝ E) (i : Fin n) (w : Coeff n) := max (threshold B i w) 0 ^ 2

private lemma threshold_test (B : Basis (Fin n) ℝ E) (i : Fin n) : Test (threshold B i) :=
  (Test.matrix_coord B i).sub (Test.coord i)

private lemma cost_test (B : Basis (Fin n) ℝ E) (i : Fin n) : Test (cost B i) := by
  have ht := threshold_test B i
  have h : Test (fun w => max (threshold B i w) 0) := by
    refine ⟨ht.cont.max continuous_const,fun c hc => ?_⟩
    obtain ⟨M,hM,he⟩ := ht.bound c hc
    refine ⟨M,hM,fun w => ?_⟩
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (he _)) (by positivity)
  change Test (fun w => max (threshold B i w) 0 ^ 2)
  simp only [sq]
  exact h.mul h

private lemma bounded {f : Coeff n → ℝ} (hc : Continuous f) (h : ∀ w, |f w| ≤ 1) : Test f := by
  refine ⟨hc,fun c hc => ⟨1,zero_le_one,fun w => ?_⟩⟩
  exact (h w).trans (one_le_mul_of_one_le_of_one_le le_rfl (one_le_exp (by positivity)))

private lemma threshold_shift (i : Fin n) (hi : ‖B i‖ = 1) (w : Coeff n) (s : ℝ) :
    threshold B i (w + shift i s) = threshold B i w := by
  have he : Pi.single i (1 : ℝ) = B.equivFun (B i) := by
    funext k
    simp only [Pi.single_apply,Basis.equivFun_self,eq_comm (a := k) (b := i)]
  simp only [threshold,SignedSurvival.matrix,chamber_gram,shift,he,map_add,map_smul,
    LinearEquiv.symm_apply_apply,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    hi,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Basis.equivFun_self,ite_true]
  ring

variable (hs : Signed (matrix B) 1)
include hs

/-- Conditional normal excess, in integrated form. No comparison of
marginal means or empirical moments is assumed. -/
theorem gaussian (i : Fin n) (hi : ‖B i‖ = 1) :
    1/mean B 1 i^2 ≤ 4+expect B (cost B i) := by
  let r := fun w => price (threshold B i w)
  let F := fun w => g (r w) (w i)
  let D := fun w => dg (r w) (w i)
  have hr (w) : 2 ≤ r w := price_lb _
  have hp (w) : 0 < r w := price_pos _
  have hc : Continuous r := (((threshold_test B i).cont.max continuous_const).pow 2 |>.const_add 4).sqrt
  have hF : Test F := by
    refine bounded (hc := ?_) ?_
    · unfold F g
      fun_prop (disch := intro w; exact (add_pos_of_pos_of_nonneg (hp w) (abs_nonneg _)).ne')
    intro w
    have h := hp w
    rw [show F w = w i/(r w+|w i|) from rfl,abs_div,
      abs_of_pos (show 0 < r w+|w i| by positivity),div_le_one (by positivity)]
    exact le_add_of_nonneg_left h.le
  have hD : Test D := by
    refine bounded (hc := ?_) ?_
    · unfold D dg
      fun_prop (disch := intro w; have := hp w; positivity)
    intro w
    have h := hp w
    rw [show D w = r w/(r w+|w i|)^2 from rfl,abs_of_pos (by positivity),div_le_one (by positivity)]
    nlinarith only [hr w,abs_nonneg (w i)]
  let R := fun w => D w - matrix B w i*F w
  have hR : Test R := hD.sub ((Test.matrix_coord B i).mul hF)
  have hzero : expect B R = 0 := by
    apply integral_partial_zero i (hF.integrable hs i) (hR.integrable hs i)
    · intro w hw; simp [F,g,hw]
    intro w s
    have hy : HasDerivAt (fun t => (w + shift i t) i) 1 s := by
      simpa [shift] using (hasDerivAt_id' s).const_add (w i)
    have hf : HasDerivAt (fun t => F (w + shift i t)) (D (w + shift i s)) s := by
      simp only [F,D,r,threshold_shift i hi]
      simpa only [Function.comp_def,mul_one] using (deriv_g (hp w) _).comp s hy
    refine (hf.fun_mul (translated_deriv B 1 i s w)).congr_deriv ?_
    simp only [R,gradient,translated,div_one]
    ring
  let m := mean B 1 i
  have hm : 0 < m := mean_pos hs i
  let H := fun w => m^3*(4+cost B i w) + 2*(w i+R w)
  have hH : Test H := ((Test.const _).mul ((Test.const _).add (cost_test B i))).add
    ((Test.const _).mul ((Test.coord i).add hR))
  have hl : expect B (fun _ => 3*m) ≤ expect B H := by
    have hn : 0 < (Fintype.card (Fin n):ℝ) := by rw [Fintype.card_fin]; exact_mod_cast Nat.zero_lt_of_lt i.isLt
    have hρ := density_law hs (gram_continuous _ _ _) zero_lt_one hn 0
    apply integral_mono_ae ((Test.const _).integrable hs i) (hH.integrable hs i)
    filter_upwards [ae_restrict_mem (measurableSet_Ici (a := (0:Coeff n)))] with w hw
    apply mul_le_mul_of_nonneg_right _ (hρ.pos w).le
    have h := scalar (threshold B i w) (w i) (hw i)
    rw [show threshold B i w+w i = matrix B w i by unfold threshold; ring] at h
    exact (tangent (threshold B i w) m hm.le).trans (add_le_add (le_refl _)
      (mul_le_mul_of_nonneg_left (by change 1/r w ≤ w i+R w; exact sub_le_iff_le_add'.mp h)
        (by norm_num : (0:ℝ) ≤ 2)))
  have hconst (c : ℝ) : expect B (fun _ => c) = c := by
    simpa only [mul_one,expect_one hs i] using expect_mul B c (fun _ => 1)
  unfold H at hl
  rw [hconst,expect_add hs i ((Test.const _).mul ((Test.const _).add (cost_test B i)))
    ((Test.const _).mul ((Test.coord i).add hR)),expect_mul,expect_mul,
    expect_add hs i (Test.const _) (cost_test B i),hconst,expect_add hs i (Test.coord i) hR,hzero,
    show expect B (fun w => w i) = m from rfl] at hl
  change 1/m^2 ≤ _
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hm
  linarith only [hl]

omit hs in
private lemma cost_smul (B : Basis (Fin n) ℝ E) (i : Fin n) {r : ℝ}
    (hr : 0 ≤ r) (w : Coeff n) : cost B i (r • w) = r^2*cost B i w := by
  unfold cost threshold
  rw [SignedSurvival.matrix,chamber_gram,chamber_gram,map_smul,real_inner_smul_right,
    Pi.smul_apply,smul_eq_mul,← mul_sub,← mul_pow,
    mul_max_of_nonneg _ _ hr,mul_zero]

private lemma angular_cost (i : Fin n) :
    expect B (fun w => cost B i (angularW (chamberDeformation B 0 0) 0 0 1 w)) =
      expect B (cost B i) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  let H := fun w : Coeff n => cost B i (fun j => |w j|)
  have hc : Continuous H := (cost_test B i).cont.comp
    (continuous_pi fun j => (continuous_apply j).abs)
  have hh (r : ℝ) (x : Coeff n) : H (r • x) = r^2 * H x := by
    have he : (fun j => |(r • x) j|) = |r| • (fun j => |x j|) := by
      funext j
      simp only [Pi.smul_apply,smul_eq_mul,abs_mul]
    unfold H
    rw [he,cost_smul B i (abs_nonneg _),sq_abs]
  have he (w : Coeff n) (hw : 0 ≤ w) : H w = cost B i w :=
    congrArg (cost B i) (funext fun j => abs_of_nonneg (hw j))
  have h := (angularW_moment (D := chamberDeformation B 0 0) (d := 0) (a := 0)
    hs hn zero_lt_one hc (fun _ => sq_nonneg _) hh).2
  refine Eq.trans (integral_congr_ae ?_) (h.trans (integral_congr_ae ?_))
  · filter_upwards [ae_restrict_mem (measurableSet_Ici (a := (0:Coeff n)))] with w hw
    rw [he (angularW (chamberDeformation B 0 0) 0 0 1 w)
      (fun j => mul_nonneg (by positivity) (hw j))]
    rfl
  filter_upwards [ae_restrict_mem (measurableSet_Ici (a := (0:Coeff n)))] with w hw
  rw [he _ hw]
  rfl

omit hs in
private lemma cutoff_ge (i : Fin n) (hi : ‖B i‖ = 1) (x : E) (hx : x ∈ basisInterior B) :
    cost B i (angularW (chamberDeformation B 0 0) 0 0 1 (B.equivFun x)) ≤
      max (cutoff B i x) 0 ^ 2 := by
  have h : gramQuadratic (chamberDeformation B 0 0) 0 0 (B.equivFun x) = ‖x‖^2 := by
    simp only [gramQuadratic,chamber_gram,LinearEquiv.symm_apply_apply,← real_inner_self_eq_norm_sq]
    have he : (∑ k, B.equivFun x k • B k) = x :=
      (B.equivFun_symm_apply _).symm.trans (B.equivFun.symm_apply_apply x)
    conv_rhs => lhs; rw [← he]
    rw [sum_inner]
    simp only [real_inner_smul_left]
  rw [angularW,h,mul_one,sqrt_sq (norm_nonneg _),cost_smul B i (by positivity),
    cost,threshold,SignedSurvival.matrix,chamber_gram,LinearEquiv.symm_apply_apply,← mul_pow,
    cutoff_face B i hi]
  have he : ⟪B i,face B i x⟫ = ⟪B i,x⟫ - B.equivFun x i := by
    rw [face,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hi]
    ring
  rw [← he]
  apply pow_le_pow_left₀ (mul_nonneg (by positivity) (le_max_right _ _)) _ 2
  rcases le_total ⟪B i,face B i x⟫ 0 with ha|ha
  · rw [max_eq_right ha,mul_zero]; exact le_max_right _ _
  rw [max_eq_left ha,div_mul_eq_mul_div,mul_div_assoc]
  apply le_trans _ (le_max_left _ _)
  have hf : 0 < ‖face B i x‖ ∨ ⟪B i,face B i x⟫ = 0 := by
    by_cases hz : face B i x = 0
    · right; simp [hz]
    exact Or.inl (norm_pos_iff.mpr hz)
  rcases hf with hp|hz
  · have hv : ‖face B i x‖ ≤ ‖x‖ := by
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [face,norm_sub_sq_real,real_inner_smul_right,real_inner_comm,norm_smul,
        Real.norm_eq_abs,hi,mul_one,sq_abs]
      rw [he] at ha
      nlinarith only [mul_nonneg (hx i).le ha,sq_nonneg (B.equivFun x i)]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left ha hp hv) (by positivity)
  simp [hz]

omit hs

private lemma b_nonneg (w : SignedCoupling.Data p n t K a) {x : ℝ} (hx : x ∈ band n) :
    0 ≤ b n t x := by
  have hl := SignedTangent.loss w.dim_pos w.threshold w.t_pos.le hx
  exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hl)
    (by have := le_max_right (e n t x) 0; positivity)

/-- An affine price in `b` for every nonnegative supporting slope.
The slope is optimized only after averaging; it may vanish. -/
private lemma cap (w : SignedCoupling.Data p n t K a) {x r : ℝ} (hx : x ∈ band n) (hr : 0 ≤ r) :
    r * max x 0 ^ 2 ≤ r*t^2+r^2+(1+r/t^2)*p.s (b n t x) := by
  have ht := w.t_pos
  have hn : 0 < (n:ℝ) := by linarith only [w.dim]
  have hα := p.α_pos
  have hb : 0 ≤ p.s (b n t x) := by
    have := b_nonneg w hx
    unfold SignedScore.Band.s
    positivity
  rcases le_total x t with h|h
  · have hm := pow_le_pow_left₀ (le_max_right x 0) (max_le h ht.le) 2
    exact (mul_le_mul_of_nonneg_left hm hr).trans ((le_add_of_nonneg_right (sq_nonneg r)).trans
      (le_add_of_nonneg_right (by positivity)))
  have hx' : 0 < x := ht.trans_le h
  have hprice : (t*(x-t))^2 ≤ p.s (b n t x) := by
    have he := right_loss w.dim_pos w.threshold ht.le hx h
    have hrad := rad_pos hn w.threshold
    have h₁ : p.α*t ≤ ((n:ℝ)-1)*t/rad n t := by
      have ha : p.α ≤ ((n:ℝ)-1)/n := by
        rw [SignedScore.Band.α,sub_div,div_self hn.ne']
        exact sub_le_sub_left w.rho _
      have hm : 0 ≤ (n:ℝ)-1 := by linarith only [w.dim]
      exact (mul_le_mul_of_nonneg_right ha ht.le).trans (by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_left (mul_nonneg hm ht.le) hrad (sub_le_self _ (sq_nonneg _)))
    rw [SignedScore.Band.s,le_div_iff₀ (by positivity)]
    linarith only [he,mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg hα.le ht.le) h₁ 2) (sq_nonneg (x-t))]
  rw [max_eq_left hx'.le]
  have hu := mul_le_mul_of_nonneg_left hprice (by positivity : 0 ≤ 1+r/t^2)
  apply le_trans _ (add_le_add (le_refl _) hu)
  field_simp
  linarith only [sq_nonneg (r-t*(x-t))]

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

def z (B : Basis (Fin n) ℝ E) (t : ℝ) (i : Fin n) :=
  rowMass B t i/(stdGaussian E).real (basisInterior B)

omit [BorelSpace E] in
theorem z_nonneg (w : SignedCoupling.Data p n t K a) (_hu : ∀ i, ‖B i‖ = 1) (i : Fin n) :
    0 ≤ z B t i := by
  exact div_nonneg (integral_nonneg fun x => b_nonneg w (cutoff_mem B i x)) (by positivity)

include hs

private lemma price_avg (w : SignedCoupling.Data p n t K a) (i : Fin n)
    (hi : ‖B i‖ = 1) {r : ℝ} (hr : 0 ≤ r) :
    r*expect B (cost B i) ≤ r*t^2+r^2+(1+r/t^2)*p.s (z B t i) := by
  have hn : 0 < (n:ℝ) := by linarith only [w.dim]
  let μ := (stdGaussian E).restrict (basisInterior B)
  let M := (stdGaussian E).real (basisInterior B)
  let F := fun y => cost B i (angularW (chamberDeformation B 0 0) 0 0 1 y)
  have hf : Measurable F := (cost_test B i).cont.measurable.comp
    ((measurable_const.div (gramQuadratic_continuous _ _ _).sqrt.measurable).smul measurable_id)
  have hp : 0 < M := (SignedCentroid.chamber_integral hs hn).1
  let D := (1+r/t^2)*(2/p.α^2)
  have hb := b_integrable B w.dim_pos w.threshold w.t_pos.le i hi
  have hb' : Integrable (fun x => D*b n t (cutoff B i x)) μ := Integrable.const_mul hb D
  have h : (∫ x, r*F (B.equivFun x) ∂μ) ≤
      ∫ x, r*t^2+r^2+D*b n t (cutoff B i x) ∂μ := by
    apply integral_mono_of_nonneg (Eventually.of_forall fun x => mul_nonneg hr (sq_nonneg _))
      ((integrable_const _).add hb')
    filter_upwards [ae_restrict_mem (open_basisInterior B).measurableSet] with x hx
    apply (mul_le_mul_of_nonneg_left (cutoff_ge i hi x hx) hr).trans
    apply (cap w (cutoff_mem B i x) hr).trans_eq
    simp only [Pi.add_apply,D,SignedScore.Band.s]
    ring
  rw [integral_const_mul,integral_add (integrable_const _) hb',integral_const_mul] at h
  unfold μ at h
  rw [setIntegral_const,smul_eq_mul,(SignedCentroid.chamber_integral hs hn).2 F hf] at h
  change r*(M*expect B F) ≤ M*(r*t^2+r^2)+D*rowMass B t i at h
  have he : expect B F = expect B (cost B i) := angular_cost hs i
  rw [he] at h
  apply le_of_mul_le_mul_left _ hp
  rw [SignedScore.Band.s,z]
  change _ ≤ M * (r*t^2+r^2+(1+r/t^2)*(2*(rowMass B t i/M)/p.α^2))
  unfold D at h
  have ha := p.α_pos
  have ht := w.t_pos
  field_simp at h ⊢
  linarith only [h]

private lemma cost_avg (w : SignedCoupling.Data p n t K a) (i : Fin n) (hi : ‖B i‖ = 1) :
    expect B (cost B i) ≤ t^2 + 2*√(p.s (z B t i)) + p.s (z B t i)/t^2 := by
  let S := p.s (z B t i)
  let d := expect B (cost B i) - t^2 - S/t^2
  suffices d ≤ 2*√S by unfold d S at this; linarith only [this]
  rcases le_total d 0 with h|h
  · exact h.trans (by positivity)
  have hp := price_avg hs w i hi (show 0 ≤ d/2 by positivity)
  have he : d^2 ≤ 4*S := by
    change d/2*expect B (cost B i) ≤ d/2*t^2+(d/2)^2+(1+d/2/t^2)*S at hp
    rw [show expect B (cost B i) = d+t^2+S/t^2 by unfold d; ring,
      add_mul 1,div_mul_eq_mul_div (d/2) (t^2),mul_div_assoc (d/2) S] at hp
    linarith only [hp]
  have hs' : 0 ≤ S := by linarith only [he,sq_nonneg d]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt hs']
  linarith only [he]

omit hs in
/-- The precise diagonal estimate `(sig:mi)` for the losses used by
the chamber exit identity. -/
theorem mi (w : SignedCoupling.Data p n t K a) (hs : Signed (matrix B) 1)
    (hu : ∀ i, ‖B i‖ = 1) :
    SignedTrace.Mi B p t (z B t) := by
  intro i
  have he := (gaussian hs i (hu i)).trans
    (add_le_add (le_refl _) (cost_avg hs w i (hu i)))
  have ht := w.t_pos
  have h₂ := w.t₂
  have h₁ := p.t₂_pos
  have hS : 0 ≤ p.s (z B t i) := by
    have := z_nonneg w hu i
    unfold SignedScore.Band.s
    positivity
  rw [mul_pow,mul_comm (t^2),← div_div]
  apply (div_le_div_of_nonneg_right he (sq_nonneg _)).trans
  have ht' : 0 < t^2 := by positivity
  rw [← add_assoc (4:ℝ),← add_assoc (4:ℝ),add_div,add_div,add_div,div_self ht'.ne',
    add_comm (4/t^2),← div_mul_eq_div_div,← sq]
  exact add_le_add (add_le_add (add_le_add (le_refl _) (div_le_div_of_nonneg_left (by norm_num) h₁ h₂))
    (div_le_div_of_nonneg_left (by positivity) h₁ h₂))
    (div_le_div_of_nonneg_left hS (by positivity) (pow_le_pow_left₀ h₁.le h₂ 2))

end SphericalCovering.SignedMeanPrice
end
