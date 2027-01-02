module

public import AngularTangents
public import AngularTest

@[expose] public section

noncomputable section
namespace SphericalCovering.AngularLoss
open Module Finset MeasureTheory

variable {n : ℕ} {K d a shift : ℝ} {D : Operator (Fin n)}
    {H C b : ℝ → ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B : Basis (Fin n) ℝ E} {r : ℝ} {R : Band}

/-- Average coordinate on the angular section, prior to deleting a coordinate. -/
def angularS (D : Operator (Fin n)) (d a K : ℝ) (w : Fin n → ℝ) :=
  (∑ i, angularW D d a K w i) / n

def angularXi (D : Operator (Fin n)) (d a K : ℝ) (C : ℝ → ℝ) (i : Fin n) :=
  ∫ w, angularW D d a K w i * C (angularS D d a K w) * density (gram D d a) K w
    ∂orthant (Fin n)

/-- The unshifted support mean; the centered comparison uses `angularB₀ + shift`. -/
def angularB₀ (D : Operator (Fin n)) (d a K : ℝ) (b : ℝ → ℝ) :=
  ∫ w, b (angularS D d a K w) * density (gram D d a) K w ∂orthant (Fin n)

theorem angularS_bounds (hm : Signed (gram D d a) K) (hn : 0 < (n : ℝ)) (hk : 0 < K)
    {w : Fin n → ℝ} (hw : 0 ≤ w) : angularS D d a K w ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hz : w = 0
  · simp [angularS, hz, angularW]
  let W := angularW D d a K w
  have hW : 0 ≤ W := fun i => mul_nonneg
    (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (hw i)
  refine ⟨div_nonneg (sum_nonneg (fun i _ => hW i)) hn.le, (div_le_iff₀ hn).mpr ?_⟩
  rw [one_mul]
  apply le_of_sq_le_sq _ hn.le
  apply le_of_mul_le_mul_left _ hk
  have h := hm W
  rw [Fintype.card_fin] at h
  have he := angularW_quadratic hm hn hk hw hz
  exact h.trans_eq (by change (n : ℝ)*gramQuadratic D d a W = _; unfold W; rw [he]; ring)

/-- Continuous statistics of the angular section, optionally multiplied by
one bounded measurable function of the deleted-coordinate statistic. -/
private theorem field_integrable (hm : Signed (gram D d a) K) (hn : 0 < (n : ℝ)) (hk : 0 < K)
    {F : (Fin n → ℝ) → ℝ} (hf : Continuous F) {g : (Fin n → ℝ) → ℝ} (hg : Measurable g)
    {M : ℝ} (hb : ∀ w, 0 ≤ w → |g w| ≤ M) :
    Integrable (fun w => g w * F (angularW D d a K w) * density (gram D d a) K w)
      (orthant (Fin n)) := by
  let W := angularW D d a K
  have hh : Measurable W :=
    (measurable_const.div (gramQuadratic_continuous D d a).sqrt.measurable).smul measurable_id
  have h := density_law hm (gram_continuous D d a) hk (by simpa using hn) D
  obtain ⟨A,hA⟩ := (isCompact_closedBall (0 : Fin n → ℝ) (n : ℝ)).bddAbove_image hf.abs.continuousOn
  refine (h.finite.const_mul (M*A)).mono'
    ((hg.mul (hf.measurable.comp hh)).mul h.cont.measurable).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume)
    (measurableSet_Ici (a := (0 : Fin n → ℝ)))] with w hw
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (h.pos w)]
  have ha : |F (W w)| ≤ A := hA ⟨W w, Metric.mem_closedBall.mpr (by
    rw [dist_zero_right]; exact angularW_norm_le hm hn hk hw), rfl⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul (hb w hw) ha (abs_nonneg _)
    ((abs_nonneg _).trans (hb w hw))) (h.pos w).le

theorem angular_stat_integrable (hm : Signed (gram D d a) K) (hn : 0 < (n : ℝ)) (hk : 0 < K)
    {F : (Fin n → ℝ) → ℝ} (hf : Continuous F) :
    Integrable (fun w => F (angularW D d a K w) * density (gram D d a) K w) (orthant (Fin n)) := by
  simpa only [one_mul] using field_integrable hm hn hk hf (g := fun _ => 1)
    measurable_const (M := 1) (fun _ _ => le_of_eq abs_one)

theorem exit_stat_integrable (hm : Signed (gram D d a) K) (hn : 0 < (n : ℝ)) (hk : 0 < K)
    {g : ℝ → ℝ} (hg : Measurable g) {M : ℝ} (hb : ∀ x ∈ Set.Icc (0 : ℝ) 1, |g x| ≤ M)
    (i : Fin n) : Integrable (fun w => exitField D d a K g w i * density (gram D d a) K w)
      (orthant (Fin n)) := by
  simpa only [mul_one] using field_integrable hm hn hk (F := fun _ => 1) continuous_const
    (exitField_measurable D d a K hg i) (fun w hw => hb _ (exitT_bounds hm hk hw i))

/-- Each linear row commutes with the `WC(S)` expectation, with no sign
restriction on the coefficients of `C` or the row. -/
theorem angularXi_image (hm : Signed (gram D d a) K) (hn : 0 < (n : ℝ)) (hk : 0 < K)
    (hc : Continuous C) (i : Fin n) :
    (∫ w, D (angularW D d a K w) i * C (angularS D d a K w) * density (gram D d a) K w
      ∂orthant (Fin n)) = D (angularXi D d a K C) i := by
  let W := angularW D d a K
  let ρ := density (gram D d a) K
  let V := fun w => (C (angularS D d a K w) * ρ w) • W w
  have hv : Integrable V (orthant (Fin n)) := by
    apply (integrable_pi_iff).mpr
    intro j
    have h := angular_stat_integrable hm hn hk
      (F := fun z => z j * C ((∑ k, z k)/n)) (by fun_prop)
    refine h.congr (Filter.Eventually.of_forall fun w => ?_)
    change W w j * C (angularS D d a K w) * ρ w = C (angularS D d a K w) * ρ w * W w j
    ring
  let T := LinearMap.toContinuousLinearMap D
  have he : (∫ w, V w ∂orthant (Fin n)) = angularXi D d a K C := by
    funext j
    rw [eval_integral (f := V) hv.eval, angularXi]
    apply integral_congr_ae
    filter_upwards with w
    simp only [V, ρ, W, Pi.smul_apply, smul_eq_mul]
    ring
  rw [← he]
  change _ = T (∫ w, V w ∂orthant (Fin n)) i
  rw [← T.integral_comp_comm hv, eval_integral (T.integrable_comp hv).eval]
  apply integral_congr_ae
  filter_upwards with w
  change _ = D ((C (angularS D d a K w) * ρ w) • W w) i
  rw [map_smul, Pi.smul_apply, smul_eq_mul]
  unfold W ρ
  ring

private theorem angular_sum_mean (hm : Signed (gram D d a) K) (hn : 0 < (n : ℝ)) (hk : 0 < K) :
    (∫ w, angularS D d a K w * density (gram D d a) K w ∂orthant (Fin n)) =
      (∑ i, angularMean D d a K i)/n := by
  have hi (i : Fin n) (_ : i ∈ univ) := angular_stat_integrable hm hn hk (continuous_apply i)
  simp only [angularS, div_mul_eq_mul_div, integral_div, Finset.sum_mul, angularMean]
  rw [integral_finsetSum _ hi]

/-- Integrating the scalar supporting line gives the unshifted support input. -/
theorem angularB₀_support (hm : Signed (gram D d a) K) (hn : 0 < (n : ℝ)) (hk : 0 < K)
    (hb : Continuous b) {S ℓ b₀ b₁ : ℝ} (hS : n*S = ∑ i, angularMean D d a K i)
    (hs : ∀ s ∈ Set.Icc (0 : ℝ) 1, b₀ + b₁ * (s-ℓ) ≤ b s) :
    b₀ + b₁ * (S-ℓ) ≤ angularB₀ D d a K b := by
  let ρ := density (gram D d a) K
  have h := density_law hm (gram_continuous D d a) hk (by simpa using hn) D
  have hi : Integrable (fun w => angularS D d a K w * density (gram D d a) K w)
      (orthant (Fin n)) :=
    angular_stat_integrable hm hn hk (F := fun z => (∑ i, z i)/n) (by fun_prop)
  have hle : (∫ w, (b₀-b₁*ℓ)*ρ w + b₁*(angularS D d a K w * ρ w) ∂orthant (Fin n)) ≤
      angularB₀ D d a K b := by
    refine integral_mono_ae ((h.finite.const_mul _).add (hi.const_mul _))
      (angular_stat_integrable hm hn hk (F := fun z => b ((∑ i, z i)/n)) (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem (μ := volume)
      (measurableSet_Ici (a := (0 : Fin n → ℝ)))] with w hw
    have he := mul_le_mul_of_nonneg_right (hs _ (angularS_bounds hm hn hk hw)) (h.pos w).le
    unfold ρ
    linarith only [he]
  unfold ρ at hle
  rw [integral_add (h.finite.const_mul _) (hi.const_mul _), integral_const_mul,
    integral_const_mul, h.prob, angular_sum_mean hm hn hk, ← hS, mul_div_cancel_left₀ _ hn.ne'] at hle
  linarith only [hle]

/-- Symmetrized regular mean, defined without choosing an exit label. -/
def regularExitAverage (n : ℕ) (K : ℝ) (g : ℝ → ℝ) :=
  let d := regularD n K
  let a := regularA n K
  let τ := density (gram (0 : Operator (Fin n)) d a) K
  (∫ w, (∑ i, exitField 0 d a K g w i) * τ w ∂orthant (Fin n)) / n

private theorem regular_data (hr : R.Covers n K) :
    0 < (n : ℝ) ∧ 0 < K ∧
    Signed (gram (0 : Operator (Fin n)) (regularD n K) (regularA n K)) K := by
  obtain ⟨hn,hk,_,hd,_,_,he⟩ := hr.bounds
  exact ⟨by linarith, by linarith, regular_signed (by linarith) (by rwa [Fintype.card_fin])⟩

theorem regularExitAverage_eq (hr : R.Covers n K) {g : ℝ → ℝ} (hg : Measurable g)
    {M : ℝ} (hb : ∀ x ∈ Set.Icc (0 : ℝ) 1, |g x| ≤ M) (i : Fin n) :
    let d := regularD n K
    let a := regularA n K
    let τ := density (gram (0 : Operator (Fin n)) d a) K
    regularExitAverage n K g = ∫ w, exitField 0 d a K g w i * τ w ∂orthant (Fin n) := by
  intro d a τ
  obtain ⟨hn,hk,hm⟩ := regular_data hr
  have he (j : Fin n) : (∫ w, exitField 0 d a K g w j * τ w ∂orthant (Fin n)) =
      ∫ w, exitField 0 d a K g w i * τ w ∂orthant (Fin n) := by
    have h := regular_density_perm d a K (Equiv.swap j i) (fun w => exitField 0 d a K g w i)
    dsimp only at h
    simp only [exitField_perm, Equiv.swap_apply_right, mul_comm (density _ _ _)] at h
    exact h
  change (∫ w, (∑ j, exitField 0 d a K g w j) * τ w ∂orthant (Fin n)) / n = _
  simp only [Finset.sum_mul]
  have hi (j : Fin n) (_ : j ∈ univ) :
      Integrable (fun w => exitField 0 d a K g w j * τ w) (orthant (Fin n)) :=
    exit_stat_integrable hm hn hk hg hb j
  rw [integral_finsetSum _ hi]
  simp only [he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel_left₀ _ hn.ne']

theorem regularExitAverage_bounds (hr : R.Covers n K) {g : ℝ → ℝ} (hg : Measurable g)
    {l u : ℝ} (hb : ∀ x ∈ Set.Icc (0 : ℝ) 1, l ≤ g x ∧ g x ≤ u) :
    l ≤ regularExitAverage n K g ∧ regularExitAverage n K g ≤ u := by
  obtain ⟨hn,hk,hm⟩ := regular_data hr
  let d := regularD n K
  let a := regularA n K
  let τ := density (gram (0 : Operator (Fin n)) d a) K
  have h := density_law hm (gram_continuous 0 d a) hk (by simpa using hn) 0
  let i : Fin n := ⟨0,by exact_mod_cast hn⟩
  have hbg (x) (hx : x ∈ Set.Icc (0 : ℝ) 1) : |g x| ≤ max (-l) u :=
    abs_le.mpr ⟨(neg_le.mp (le_max_left _ _)).trans (hb x hx).1,
      (hb x hx).2.trans (le_max_right _ _)⟩
  rw [regularExitAverage_eq hr hg hbg i]
  have hi := exit_stat_integrable hm hn hk hg hbg i
  have he (c : ℝ) : (∫ w, c * τ w ∂orthant (Fin n)) = c := by
    unfold τ
    rw [integral_const_mul,h.prob,mul_one]
  constructor
  · refine (he l).symm.le.trans (integral_mono_ae (h.finite.const_mul l) hi ?_)
    filter_upwards [ae_restrict_mem (μ := volume)
      (measurableSet_Ici (a := (0 : Fin n → ℝ)))] with w hw
    exact mul_le_mul_of_nonneg_right (hb _ (exitT_bounds hm hk hw i)).1 (h.pos w).le
  · refine (integral_mono_ae hi (h.finite.const_mul u) ?_).trans (he u).le
    filter_upwards [ae_restrict_mem (μ := volume)
      (measurableSet_Ici (a := (0 : Fin n → ℝ)))] with w hw
    exact mul_le_mul_of_nonneg_right (hb _ (exitT_bounds hm hk hw i)).2 (h.pos w).le

theorem regularExitAverage_center (hr : R.Covers n K) {j₀ : ℝ → ℝ} (hj : Measurable j₀)
    (hb : ∀ x ∈ Set.Icc (0 : ℝ) 1, |j₀ x| ≤ eps) (i : Fin n) :
    let d := regularD n K
    let a := regularA n K
    let τ := density (gram (0 : Operator (Fin n)) d a) K
    (∫ w, exitField 0 d a K (fun x => j₀ x - regularExitAverage n K j₀) w i * τ w
      ∂orthant (Fin n)) = 0 := by
  intro d a τ
  obtain ⟨hn,hk,hm⟩ := regular_data hr
  have h := density_law hm (gram_continuous 0 d a) hk (by simpa using hn) 0
  change (∫ w, (exitField 0 d a K j₀ w i - regularExitAverage n K j₀) * τ w
    ∂orthant (Fin n)) = 0
  simp only [sub_mul]
  unfold d a τ
  rw [integral_sub (exit_stat_integrable hm hn hk hj hb i) (h.finite.const_mul _),
    integral_const_mul, h.prob, mul_one, regularExitAverage_eq hr hj hb i, sub_self]

namespace DiagonalFields
variable (φ : DiagonalFields n K shift)

def regularF := 1 - eps + regularExitAverage n K φ.f

theorem regularF_bound (hr : R.Covers n K) : |φ.regularF - 1| ≤ eps := by
  have h := regularExitAverage_bounds hr φ.mf φ.bf
  unfold regularF
  exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩

/-- The centering constant is forced by the regular law, not a free cost. -/
theorem shift_eq (hr : R.Covers n K) :
    shift = regularExitAverage n K (fun t => φ.j t + shift) := by
  obtain ⟨hn,hk,hm⟩ := regular_data hr
  have h := density_law hm (gram_continuous 0 _ _) hk (by simpa using hn) 0
  let i : Fin n := ⟨0,by exact_mod_cast hn⟩
  have hb (x) (hx : x ∈ Set.Icc (0 : ℝ) 1) : |φ.j x| ≤ eps + |shift| := by
    exact (le_trans (le_of_eq (congrArg abs (add_sub_cancel_right (φ.j x) shift).symm))
      (abs_sub _ _)).trans (add_le_add_left (φ.bj x hx) _)
  rw [regularExitAverage_eq hr (φ.mj.fun_add measurable_const) φ.bj i]
  have he := φ.centered i
  simp only [exitField, add_mul] at he ⊢
  have hi := exit_stat_integrable hm hn hk φ.mj hb i
  unfold exitField at hi
  rw [integral_add hi (h.finite.const_mul _), integral_const_mul, h.prob, he, zero_add, mul_one]

include φ in
theorem shift_bound (hr : R.Covers n K) : |shift| ≤ eps := by
  rw [φ.shift_eq hr]
  exact abs_le.mpr (regularExitAverage_bounds hr (φ.mj.fun_add measurable_const)
    (fun x hx => abs_le.mp (φ.bj x hx)))

/-- The angular statistic whose conditional mean is `j(T,x) - j₀(T)`.
Both terms use the unshifted certificate, so the centering cost cancels. -/
def jResidual (D : Operator (Fin n)) (d a : ℝ) (C b : ℝ → ℝ) (i : Fin n)
    (w : Fin n → ℝ) :=
  let W := angularW D d a K w
  let S := angularS D d a K w
  W i * C S - b S + theta * (D W i * C S) - (exitField D d a K φ.j w i + shift)

def J (B : Basis (Fin n) ℝ E) (C b : ℝ → ℝ) (i : Fin n) :=
  let d := regularD n K
  let a := regularA n K
  let D := chamberDeformation B d a
  ∫ w, φ.jResidual D d a C b i w * density (gram D d a) K w ∂orthant (Fin n)

/-- The correction subtracted from the uncentered ray price. `φ.f` already
includes the constant `-1 + eps`, which is undone before averaging. -/
def priceCorrection (D : Operator (Fin n)) (d a : ℝ) (H C : ℝ → ℝ) (i : Fin n)
    (w : Fin n → ℝ) :=
  let W := angularW D d a K w
  let S := angularS D d a K w
  (S - W i) * H S + D W i * C S + exitField D d a K φ.f w i +
    exitField D d a K φ.g w i * D W i + (1 - eps)

def P (B : Basis (Fin n) ℝ E) (c : ℝ) (H C : ℝ → ℝ) (i : Fin n) :=
  let d := regularD n K
  let a := regularA n K
  let D := chamberDeformation B d a
  c * rayMean (basisForm B) i -
    ∫ w, φ.priceCorrection D d a H C i w * density (gram D d a) K w ∂orthant (Fin n)

theorem balance (hr : R.Covers n K) (hs : SignedCondition B r) (he : K = n * Real.cos r ^ 2)
    (hc : Continuous C) (hb : Continuous b) :
    let d := regularD n K
    let a := regularA n K
    let D := chamberDeformation B d a
    let ξ := angularXi D d a K C
    ∀ i, ξ i - (angularB₀ D d a K b + shift) + theta * D ξ i = φ.J B C b i + φ.jMean B i := by
  intro d a D ξ i
  obtain ⟨hn,hk,_⟩ := regular_data hr
  have hm := chamber_signed hs he d a
  let W := angularW D d a K
  let S := angularS D d a K
  let ρ := density (gram D d a) K
  have h := density_law hm (gram_continuous D d a) hk (by simpa using hn) D
  have hi : Integrable (fun w => W w i * C (S w) * ρ w) (orthant (Fin n)) :=
    angular_stat_integrable hm hn hk (F := fun z => z i * C ((∑ k, z k)/n)) (by fun_prop)
  have hB : Integrable (fun w => b (S w) * ρ w) (orthant (Fin n)) :=
    angular_stat_integrable hm hn hk (F := fun z => b ((∑ k, z k)/n)) (by fun_prop)
  have hD := D.continuous_of_finiteDimensional
  have hd : Integrable (fun w => D (W w) i * C (S w) * ρ w) (orthant (Fin n)) :=
    angular_stat_integrable hm hn hk (F := fun z => D z i * C ((∑ k, z k)/n)) (by fun_prop)
  have hj : Integrable (fun w => exitField D d a K φ.j w i * ρ w) (orthant (Fin n)) := by
    refine exit_stat_integrable hm hn hk φ.mj (M := eps + |shift|) ?_ i
    intro z hz
    exact (le_trans (le_of_eq (congrArg abs (add_sub_cancel_right (φ.j z) shift).symm))
      (abs_sub _ _)).trans (add_le_add_left (φ.bj z hz) _)
  have hρ : Integrable ρ (orthant (Fin n)) := h.finite
  have he' : φ.J B C b i = ∫ w, W w i * C (S w) * ρ w - b (S w) * ρ w +
      theta * (D (W w) i * C (S w) * ρ w) -
      (exitField D d a K φ.j w i * ρ w + shift * ρ w) ∂orthant (Fin n) := by
    apply integral_congr_ae
    filter_upwards with w
    change (W w i * C (S w) - b (S w) + theta * (D (W w) i * C (S w)) -
      (exitField D d a K φ.j w i + shift)) * ρ w = _
    ring
  rw [integral_sub ((hi.sub' hB).fun_add (hd.const_mul theta)) (hj.fun_add (hρ.const_mul shift)),
    integral_add (hi.sub' hB) (hd.const_mul theta), integral_sub hi hB,
    integral_add hj (hρ.const_mul shift), integral_const_mul, integral_const_mul] at he'
  have hval : (∫ w, ρ w ∂orthant (Fin n)) = 1 := h.prob
  have hξ : (∫ w, D (W w) i * C (S w) * ρ w ∂orthant (Fin n)) = D ξ i :=
    angularXi_image hm hn hk hc i
  rw [hval, hξ] at he'
  change φ.J B C b i = ξ i - angularB₀ D d a K b + theta * D ξ i -
    (φ.jMean B i + shift * 1) at he'
  linarith only [he']

/-- Summing the correction before averaging eliminates `H` pointwise. -/
theorem partition (hr : R.Covers n K) (hs : SignedCondition B r) (he : K = n * Real.cos r ^ 2)
    (hh : Continuous H) (hc : Continuous C) (c f₀ : ℝ) :
    let d := regularD n K
    let a := regularA n K
    let D := chamberDeformation B d a
    (∑ i, (c * rayMean (basisForm B) i - f₀)) - n * (φ.regularF - f₀) =
      (∑ i, φ.P B c H C i) + φ.loss B + ∑ i, D (angularXi D d a K C) i := by
  intro d a D
  obtain ⟨hn,hk,_⟩ := regular_data hr
  have hm := chamber_signed hs he d a
  let W := angularW D d a K
  let S := angularS D d a K
  let ρ := density (gram D d a) K
  let τ := density (gram (0 : Operator (Fin n)) d a) K
  let A := fun (w : Fin n → ℝ) (i : Fin n) => (S w - W w i) * H (S w)
  let V := fun w i => D (W w) i * C (S w)
  let F := exitField D d a K φ.f
  let G := fun w i => exitField D d a K φ.g w i * D (W w) i
  have hD := D.continuous_of_finiteDimensional
  have h := density_law hm (gram_continuous D d a) hk (by simpa using hn) D
  have hρ : Integrable ρ (orthant (Fin n)) := h.finite
  have ha (i : Fin n) : Integrable (fun w => A w i * ρ w) (orthant (Fin n)) :=
    angular_stat_integrable hm hn hk
      (F := fun z => ((∑ k, z k)/n - z i) * H ((∑ k, z k)/n)) (by fun_prop)
  have hv (i : Fin n) : Integrable (fun w => V w i * ρ w) (orthant (Fin n)) :=
    angular_stat_integrable hm hn hk (F := fun z => D z i * C ((∑ k, z k)/n)) (by fun_prop)
  have hf (i : Fin n) : Integrable (fun w => F w i * ρ w) (orthant (Fin n)) :=
    exit_stat_integrable hm hn hk φ.mf (M := 2*eps) (fun z hz => by
      rw [abs_of_nonneg (φ.bf z hz).1]; exact (φ.bf z hz).2) i
  have hg (i : Fin n) : Integrable (fun w => G w i * ρ w) (orthant (Fin n)) :=
    field_integrable hm hn hk (F := fun z => D z i) (by fun_prop)
      (exitField_measurable D d a K φ.mg i) (fun w hw => φ.bg _ (exitT_bounds hm hk hw i))
  have heP (i : Fin n) : φ.P B c H C i = c * rayMean (basisForm B) i -
      ((∫ w, A w i * ρ w ∂orthant (Fin n)) + D (angularXi D d a K C) i +
       (∫ w, F w i * ρ w ∂orthant (Fin n)) + (∫ w, G w i * ρ w ∂orthant (Fin n)) +
       (1-eps)) := by
    change c * rayMean (basisForm B) i - (∫ w, (A w i + V w i + F w i + G w i + (1-eps)) *
      ρ w ∂orthant (Fin n)) = _
    simp only [add_mul]
    have hval : (∫ w, ρ w ∂orthant (Fin n)) = 1 := h.prob
    have hξ : (∫ w, V w i * ρ w ∂orthant (Fin n)) = D (angularXi D d a K C) i :=
      angularXi_image hm hn hk hc i
    rw [integral_add ((((ha i).fun_add (hv i)).fun_add (hf i)).fun_add (hg i)) (hρ.const_mul _),
      integral_add (((ha i).fun_add (hv i)).fun_add (hf i)) (hg i),
      integral_add ((ha i).fun_add (hv i)) (hf i), integral_add (ha i) (hv i),
      integral_const_mul, hval, mul_one, hξ]
  have hA : (∑ i, ∫ w, A w i * ρ w ∂orthant (Fin n)) = 0 := by
    rw [← integral_finsetSum _ (fun i _ => ha i)]
    have hz (w) : (∑ i, A w i * ρ w) = 0 := by
      simp only [A, ← Finset.sum_mul, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hh' : n*S w = ∑ i, W w i := mul_div_cancel₀ _ hn.ne'
      rw [hh', sub_self, zero_mul, zero_mul]
    simp only [hz, integral_zero]
  let T := ∫ w, (∑ i, exitField 0 d a K φ.f w i) * τ w ∂orthant (Fin n)
  have hloss : φ.loss B =
      ((∑ i, ∫ w, F w i * ρ w ∂orthant (Fin n)) - T) +
      (∑ i, ∫ w, G w i * ρ w ∂orthant (Fin n)) := by
    rw [← integral_finsetSum _ (fun i _ => hf i), ← integral_finsetSum _ (fun i _ => hg i)]
    simp only [← Finset.sum_mul]
    rfl
  have hF : (n : ℝ)*φ.regularF = n*(1-eps) + T := by
    change (n : ℝ)*(1-eps + T/n) = _
    rw [mul_add,mul_div_cancel₀ _ hn.ne']
  simp only [heP, sum_sub_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, hA, hloss]
  linarith only [hF]

end DiagonalFields

end SphericalCovering.AngularLoss
