module

public import SignedUnit

@[expose] public section

/-! # Scalar form of the two-sphere test

All arguments are unit-sphere coordinates. The signed integrand is bounded
on the supporting interval even though the conditional threshold diverges
at the poles. Separate the clipped diagonal, the cost of clipping, the
positive-threshold pair error, and the projected trace before averaging. -/

noncomputable section
namespace SphericalCovering.SignedIntensity
open MeasureTheory Module Set Real SignedPair SignedPerpLaw SignedTangent FrameProbability

variable {n m : ℕ} {d t h a P l r s x : ℝ}

def weight (d x : ℝ) := (1-x^2)/d

def prob (n : ℕ) (l r t x : ℝ) := tail (n-1:ℝ) (threshold l r t x)

def gain (a C w : ℝ) := saving a C w + a*w

def diag (n : ℕ) (d t a P l r x : ℝ) :=
  gain a (diagonal P (prob n l r t x)) (weight d x)

def pairError (n : ℕ) (d t l r s x : ℝ) :=
  SignedUnit.error (n-1:ℝ) s (threshold l r t x) * weight d x

def trace (n : ℕ) (d t l r x : ℝ) := prob n l r t x * weight d x

private lemma weight_cont (d : ℝ) : Continuous (weight d) := by unfold weight; fun_prop

private lemma threshold_meas (l r t : ℝ) : Measurable (threshold l r t) := by
  unfold SignedPair.threshold
  fun_prop

private lemma tail_cont (hn : 4 < (n:ℝ)) : Continuous (tail (n-1:ℝ)) := by
  unfold tail
  exact ((q_cont 1 (by linarith)).comp
    (continuous_const.min (continuous_const.max continuous_id'))).div_const _

private lemma error_meas (hn : 4 < (n:ℝ)) (s : ℝ) :
    Measurable (SignedUnit.error (n-1:ℝ) s) := by
  have hc : Continuous (dens (n-1:ℝ)) := (f_cont _ (by linarith)).div_const _
  exact Measurable.ite measurableSet_Ioo
    ((measurable_const.mul measurable_id').mul hc.measurable) measurable_const

private lemma prob_meas (hn : 4 < (n:ℝ)) : Measurable (prob n l r t) :=
  (tail_cont hn).measurable.comp (threshold_meas _ _ _)

private lemma saving_meas (a : ℝ) {C w : ℝ → ℝ} (hc : Measurable C) (hw : Measurable w) :
    Measurable (fun x => saving a (C x) (w x)) := by
  unfold saving
  apply Measurable.ite
  · exact measurableSet_le ((measurable_const.mul hc).mul hw) measurable_const
  · fun_prop
  fun_prop

private lemma prob_bound (hn : 4 < (n:ℝ)) :
    ∃ M, ∀ l r t x, ‖prob n l r t x‖ ≤ M := by
  have hc : Continuous (fun y => q 1 ((n:ℝ)-1-1) y / q 1 ((n:ℝ)-1-1) (-1)) :=
    (q_cont 1 (by linarith)).div_const _
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  exact ⟨M,fun _ _ _ _ => hM _ ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩⟩

private lemma error_bound (hn : 4 < (n:ℝ)) (s : ℝ) :
    ∃ M, ∀ x, ‖SignedUnit.error (n-1:ℝ) s x‖ ≤ M := by
  have hc : Continuous (dens (n-1:ℝ)) := (f_cont _ (by linarith)).div_const _
  have hg : Continuous (fun y => SignedPerp.cost (n-1:ℝ) s * y * dens (n-1:ℝ) y) := by fun_prop
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max 0 M,fun y => ?_⟩
  unfold SignedUnit.error
  split
  · rename_i hy
    exact (hM y (Ioo_subset_Icc_self hy)).trans (le_max_right _ _)
  rw [norm_zero]
  exact le_max_left _ _

private lemma saving_bound (ha : 0 ≤ a) (C w : ℝ) :
    ‖saving a C w‖ ≤ ‖C*w^2‖ + ‖a*w‖ := by
  unfold saving
  split
  · exact norm_sub_le _ _
  rename_i h
  have hp : 0 < 2*C*w := ha.trans_lt (lt_of_not_ge h)
  have hc : C ≠ 0 := by intro he; simp [he] at hp
  apply le_trans _ (le_add_of_nonneg_left (norm_nonneg (C*w^2)))
  rw [norm_div,norm_neg,norm_pow,norm_mul,norm_mul,Real.norm_of_nonneg ha,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 4),div_le_iff₀ (by positivity)]
  have h' : a ≤ 2*‖C‖*‖w‖ := by
    rw [Real.norm_eq_abs,Real.norm_eq_abs,mul_assoc,← abs_mul]
    exact (lt_of_not_ge h).le.trans (by rw [mul_assoc]; gcongr; exact le_abs_self _)
  nlinarith only [mul_le_mul_of_nonneg_left h' ha,sq_nonneg a]

private lemma split_fn (n : ℕ) (d a P l r s : ℝ) (ht : t ≤ h) (x : ℝ) :
    SignedUnit.intensity n d t h a P l r s x =
      (Ico t h).indicator (diag n d t a P l r) x -
      a*((Ici t).indicator (fun _ => (1:ℝ)) x +
        (Ico t h).indicator (fun z => weight d z-1) x) -
      pairError n d t l r s x - (1-P)*trace n d t l r x := by
  simp only [SignedUnit.intensity,integrand,intensity,diag,gain,prob,weight,trace,pairError,
    indicator,mem_Ico,mem_Ici,Function.comp_apply]
  by_cases hx : h ≤ x
  · simp [hx,ht.trans hx,not_lt.mpr hx]
  by_cases ht' : t ≤ x
  · simp [hx,ht',lt_of_not_ge hx]
  simp [hx,ht']

lemma parts (hn : 4 < (n:ℝ)) (ha : 0 ≤ a) (d t P l r s : ℝ)
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : ∀ᵐ z ∂μ, z ∈ Ioo (-1:ℝ) 1) :
    Integrable (diag n d t a P l r) μ ∧ Integrable (fun x => weight d x-1) μ ∧
    Integrable (pairError n d t l r s) μ ∧ Integrable (trace n d t l r) μ := by
  have hi (f : ℝ → ℝ) (hf : Continuous f) : Integrable f μ := by
    obtain ⟨M,hM⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn hf.continuousOn
    exact (integrable_const M).mono' hf.aestronglyMeasurable
      (hμ.mono fun x hx => hM x (Ioo_subset_Icc_self hx))
  obtain ⟨M,hM⟩ := prob_bound hn
  obtain ⟨A,hA⟩ := error_bound hn s
  let C := fun x => diagonal P (prob n l r t x)
  have hc : Continuous (diagonal P) := by unfold SignedPair.diagonal; fun_prop
  have hcm : Measurable C := hc.measurable.comp (prob_meas hn)
  have hw := hi _ (weight_cont d)
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn hc.continuousOn
  have hb (z : ℝ) : ‖C z‖ ≤ B := hB _ (abs_le.mp (hM l r t z))
  have h2 : Integrable (fun z => C z * weight d z ^ 2) μ :=
    (hi _ ((weight_cont d).pow 2)).bdd_mul hcm.aestronglyMeasurable (Filter.Eventually.of_forall hb)
  have hsave : Integrable (fun z => saving a (C z) (weight d z)) μ :=
    (h2.norm.add (hw.const_mul a).norm).mono'
      (saving_meas a hcm (weight_cont d).measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => saving_bound ha _ _)
  refine ⟨hsave.add (hw.const_mul a),hw.sub (integrable_const _),?_,?_⟩
  · exact hw.bdd_mul ((error_meas hn s).comp (threshold_meas l r t)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => hA _)
  exact hw.bdd_mul (prob_meas (l := l) (r := r) (t := t) hn).aestronglyMeasurable
    (Filter.Eventually.of_forall (hM l r t))

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {b : F}

theorem integrable (hd : finrank ℝ F = n) (hn : 4 < (n:ℝ)) (hb : ‖b‖ = 1)
    (ha : 0 ≤ a) (ht : t ≤ h) (d P l r s : ℝ) :
    Integrable (SignedUnit.intensity n d t h a P l r s) (zonal b) := by
  have : IsFiniteMeasure (zonal b) := by unfold zonal; infer_instance
  obtain ⟨hg,hw,he,ht'⟩ := parts hn ha d t P l r s (zonal_support hd (by linarith) hb)
  have hi := (integrable_const (μ := zonal b) (1:ℝ)).indicator (measurableSet_Ici (a := t))
  have hcost := (hi.add (hw.indicator (measurableSet_Ico (a := t) (b := h)))).const_mul a
  have H := (((hg.indicator (measurableSet_Ico (a := t) (b := h))).sub hcost).sub he).sub
    (ht'.const_mul (1-P))
  exact H.congr (Filter.Eventually.of_forall fun x => (split_fn n d a P l r s ht x).symm)

/-- The four raw scalar budgets. No division by the reference cap mass. -/
def J (n : ℕ) (d t h a P l r : ℝ) := ∫ x in Ioo t h, diag n d t a P l r x * dens n x

def clip (n : ℕ) (d t h : ℝ) := ∫ x in Ioo t h, (weight d x-1) * dens n x

def cost (n : ℕ) (d t l r s : ℝ) := ∫ x in Ioo (-1:ℝ) 1, pairError n d t l r s x * dens n x

def projected (n : ℕ) (d t l r : ℝ) := ∫ x in Ioo (-1:ℝ) 1, trace n d t l r x * dens n x

private lemma strip_integral (hd : finrank ℝ F = n) (hn : 3 < (n:ℝ)) (hb : ‖b‖ = 1)
    (ht : 0 ≤ t) (hh : h ≤ 1) (g : ℝ → ℝ) :
    (∫ x, (Ico t h).indicator g x ∂zonal b) = ∫ x in Ioo t h, g x * dens n x := by
  have he : Ioo (-1:ℝ) 1 ∩ Ico t h = Ico t h := inter_eq_self_of_subset_right
    fun _ hx => ⟨lt_of_lt_of_le (by linarith) hx.1,hx.2.trans_le hh⟩
  have hi : (fun x => (Ico t h).indicator g x * dens n x) =
      (Ico t h).indicator (fun x => g x * dens n x) := by
    funext x
    by_cases hx : x ∈ Ico t h <;> simp [hx]
  rw [zonal_integral hd hn hb,hi,setIntegral_indicator measurableSet_Ico,he,
    integral_Ico_eq_integral_Ioc,integral_Ioc_eq_integral_Ioo]

theorem split_integral (hd : finrank ℝ F = n) (hn : 4 < (n:ℝ)) (hb : ‖b‖ = 1)
    (ha : 0 ≤ a) (ht : 0 ≤ t) (hth : t ≤ h) (hh : h ≤ 1) (d P l r s : ℝ) :
    (∫ x, SignedUnit.intensity n d t h a P l r s x ∂zonal b) =
      J n d t h a P l r - a*(tail n t + clip n d t h) - cost n d t l r s -
        (1-P)*projected n d t l r := by
  have : IsFiniteMeasure (zonal b) := by unfold zonal; infer_instance
  have hn' : 3 < (n:ℝ) := by linarith
  obtain ⟨hg,hw,he,ht'⟩ := parts hn ha d t P l r s (zonal_support hd hn' hb)
  have hi := (integrable_const (μ := zonal b) (1:ℝ)).indicator (measurableSet_Ici (a := t))
  have hw' := hw.indicator (measurableSet_Ico (a := t) (b := h))
  have hg' := hg.indicator (measurableSet_Ico (a := t) (b := h))
  have hcost := (hi.fun_add hw').const_mul a
  have sub {f g : ℝ → ℝ} (hf : Integrable f (zonal b)) (hg : Integrable g (zonal b)) :
      Integrable (fun z => f z - g z) (zonal b) := hf.sub hg
  simp_rw [split_fn n d a P l r s hth]
  rw [integral_sub (sub (sub hg' hcost) he) (ht'.const_mul (1-P)),
    integral_sub (sub hg' hcost) he,integral_sub hg' hcost,integral_const_mul,
    integral_add hi hw',integral_indicator measurableSet_Ici,setIntegral_const,smul_eq_mul,
    mul_one,zonal_tail_unit hd hn' hb,integral_const_mul,strip_integral hd hn' hb ht hh,
    strip_integral hd hn' hb ht hh,zonal_integral hd hn' hb,zonal_integral hd hn' hb]
  rfl

/-- Site-count independent test. `score` is the diagonal benefit net of the
three costs, multiplied by `n` and with the cap mass still cleared. -/
def score (n : ℕ) (d t h a P l r s : ℝ) :=
  n*J n d t h a P l r - a*(tail n t+n*clip n d t h) - n*cost n d t l r s -
    (1-P)*(n*projected n d t l r - (n-1:ℝ)*tail n t)

structure Test (n : ℕ) (d t h a P l r s R penalty : ℝ) : Prop where
  benefit : (1+a)*n*R*tail n t ≤ score n d t h a P l r s
  price : 1-P+a ≤ (1+a)*penalty

variable {R penalty : ℝ}

/-- Form the test from lower and upper bounds on the four one-dimensional
budgets. The constants are `J_f`, `L_c`, `C_f`, `T_f` in that order. -/
theorem of_budgets {Jf Lc Cf Tf : ℝ}
    (ha : 0 ≤ a) (hP : P ≤ 1) (hq : 0 ≤ tail n t)
    (hJ : Jf*tail n t ≤ J n d t h a P l r)
    (hL : tail n t+n*clip n d t h ≤ Lc*tail n t)
    (hC : n*cost n d t l r s ≤ Cf*tail n t)
    (hT : n*projected n d t l r - (n-1:ℝ)*tail n t ≤ Tf*tail n t)
    (hR : (1+a)*n*R ≤ n*Jf - ((1-P)*Tf+Cf+a*Lc))
    (hp : 1-P+a ≤ (1+a)*penalty) : Test n d t h a P l r s R penalty := by
  refine ⟨?_,hp⟩
  unfold score
  linarith only [mul_le_mul_of_nonneg_right hR hq,mul_le_mul_of_nonneg_left hJ (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left hL ha,hC,mul_le_mul_of_nonneg_left hT (sub_nonneg.mpr hP)]

theorem lower (hd : finrank ℝ F = n) (hn : 4 < (n:ℝ)) (hb : ‖b‖ = 1)
    (ha : 0 ≤ a) (ht : 0 ≤ t) (hth : t ≤ h) (hh : h ≤ 1) (hP : P ≤ 1)
    (hδ : 0 ≤ delta (Fin m) n (tail n t)) (test : Test n d t h a P l r s R penalty) :
    let δ := delta (Fin m) n (tail n t)
    (1+a)*n*(R*(1+δ)-penalty*δ) ≤
      m * (∫ z, SignedUnit.intensity n d t h a P l r s z ∂zonal b) + (1-P+a)*(n-1:ℝ) := by
  intro δ
  have hn' : 0 < (n:ℝ) := by linarith
  have he : n*(1+δ) = m*tail n t := by
    unfold δ delta
    rw [Fintype.card_fin]
    field_simp
    ring
  have hpen : (1-P+a)*(n-1:ℝ)*δ ≤ (1+a)*penalty*n*δ := by
    apply mul_le_mul_of_nonneg_right _ hδ
    exact (mul_le_mul_of_nonneg_left (sub_le_self (n:ℝ) zero_le_one)
      (add_nonneg (sub_nonneg.mpr hP) ha)).trans (mul_le_mul_of_nonneg_right test.price hn'.le)
  rw [split_integral hd hn hb ha ht hth hh]
  apply le_of_mul_le_mul_left _ hn'
  have h := mul_le_mul_of_nonneg_left test.benefit (Nat.cast_nonneg m)
  unfold score at h
  linarith only [h,mul_le_mul_of_nonneg_left hpen hn'.le,
    congrArg (fun z => ((1+a)*n*R-(1-P+a)*(n-1:ℝ))*z) he]

/-! ## Evaluating the scalar budgets -/

/-- Unnormalized upper second moment of a unit coordinate. -/
def second (n : ℕ) (x : ℝ) :=
  (tail n x + x*(1-x^2)*dens n x)/n

private lemma second_eq (hn : 3 < (n:ℝ)) (hx : x ∈ Ioo (-1:ℝ) 1) :
    (∫ z in x..1, z^2 * dens n z) = second n x := by
  have hp : 0 < (n:ℝ)-1 := by linarith
  have hm : 2 < (n:ℝ)-1 := by linarith
  have hx' : x ∈ band 1 := by simpa only [band,sqrt_one] using hx
  have he := second_integral zero_lt_one hm hx'
  rw [sqrt_one,sub_add_cancel,one_mul,SignedTangent.J,rad] at he
  simp only [dens,← mul_div_assoc,intervalIntegral.integral_div,he,second,tail,
    max_eq_right hx.1.le,min_eq_right hx.2.le]
  field_simp

private lemma clip_tail (hn : 3 < (n:ℝ)) (hx : x ∈ Ioo (-1:ℝ) 1) (d : ℝ) :
    (∫ z in x..1, (weight d z-1)*dens n z) =
      (1/d-1)*tail n x - second n x/d := by
  have hc : Continuous (dens n) := (f_cont _ (by linarith)).div_const _
  have h1 : (∫ z in x..1, dens n z) = tail n x := by
    rw [tail,max_eq_right hx.1.le,min_eq_right hx.2.le,q,sqrt_one]
    simp only [dens,intervalIntegral.integral_div]
  have h2 : Continuous (fun z => z^2 * dens n z / d) := by fun_prop
  rw [← h1,← second_eq hn hx,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_div,← intervalIntegral.integral_sub
      ((continuous_const.fun_mul hc).intervalIntegrable _ _) (h2.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro z _
  unfold weight
  ring

/-- Clipping excess needs only endpoint data, without a survival bound. -/
theorem clip_eq (hn : 3 < (n:ℝ)) (ht : 0 ≤ t) (hth : t ≤ h) (hh : h < 1) (d : ℝ) :
    clip n d t h = (1/d-1)*(tail n t-tail n h) - (second n t-second n h)/d := by
  have hc : Continuous (dens n) := (f_cont _ (by linarith)).div_const _
  have hi : Continuous (fun z => (weight d z-1)*dens n z) :=
    ((weight_cont d).sub continuous_const).fun_mul hc
  have he := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hi.intervalIntegrable t h) (hi.intervalIntegrable h 1)
  rw [clip_tail hn ⟨by linarith,hh⟩,clip_tail hn ⟨by linarith,hth.trans_lt hh⟩,
    intervalIntegral.integral_of_le hth,integral_Ioc_eq_integral_Ioo] at he
  unfold clip
  rw [eq_sub_iff_add_eq.mpr he]
  ring

/-- No pair cost is charged after the deleted threshold. -/
theorem cost_eq (ht : t = l*h) (hl : 0 < l) (hr : 0 < r) (hh : h ≤ 1)
    (n : ℕ) (d s : ℝ) :
    cost n d t l r s = ∫ x in Ioo (-1:ℝ) h, pairError n d t l r s x * dens n x := by
  let g := fun x => pairError n d t l r s x * dens n x
  have he : g = (Iio h).indicator g := by
    funext x
    by_cases hx : x < h
    · exact (indicator_of_mem hx g).symm
    have hu : threshold l r t x ≤ 0 := by
      rw [SignedPair.threshold,ht]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
        (mul_le_mul_of_nonneg_left (not_lt.mp hx) hl.le)) (by positivity)
    rw [indicator_of_notMem (show x ∉ Iio h from hx)]
    simp [g,pairError,SignedUnit.error,not_lt.mpr hu]
  have hi : Ioo (-1:ℝ) 1 ∩ Iio h = Ioo (-1:ℝ) h := by
    ext x
    exact ⟨fun H => ⟨H.1.1,H.2⟩,fun H => ⟨⟨H.1,H.2.trans_le hh⟩,H.2⟩⟩
  change (∫ x in Ioo (-1:ℝ) 1, g x) = ∫ x in Ioo (-1:ℝ) h, g x
  conv_lhs => rw [he,setIntegral_indicator measurableSet_Iio,hi]

/-- Unit-weight clipped diagonal, written as a minimum without a choice
of optimizer in subsequent lower bounds. -/
def envelope (a C : ℝ) := if 2*C ≤ a then C else a-a^2/(4*C)

private lemma envelope_le {C v : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ C) (hv : v ≤ 1) :
    envelope a C ≤ C*v^2 + a*(1-v) := by
  unfold envelope
  split
  · rename_i h
    linarith only [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr h),
      mul_nonneg hc (sq_nonneg (1-v))]
  rename_i h
  have hpos : 0 < C := by linarith
  field_simp
  nlinarith [sq_nonneg (2*C*v-a)]

private lemma gain_min {C w : ℝ} (ha : 0 ≤ a) (hw : 0 ≤ w) :
    ∃ v ∈ Icc (0:ℝ) 1, gain a C w = C*w^2*v^2 + a*w*(1-v) := by
  unfold gain saving
  split
  · exact ⟨1,right_mem_Icc.mpr zero_le_one,by ring⟩
  rename_i h
  have hp : 0 < 2*C*w := ha.trans_lt (lt_of_not_ge h)
  have hc : 0 < C := by
    by_contra! hn
    exact hp.not_ge (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hn) hw)
  have hw' : 0 < w := by exact pos_of_mul_pos_right hp (by positivity)
  refine ⟨a/(2*C*w),⟨div_nonneg ha hp.le,(div_le_one hp).mpr (lt_of_not_ge h).le⟩,?_⟩
  field_simp
  ring

/-- The two powers of the attenuation in the diagonal lower sum:
`w ≥ R f` and `C ≥ C₀` suffice, even across the clipping breakpoint. -/
theorem gain_lower {C C₀ w z : ℝ} (ha : 0 ≤ a) (hC : C₀ ≤ C) (hc : 0 ≤ C₀)
    (hR : 1 ≤ R) (hz : z ∈ Icc (0:ℝ) 1) (hw : R*z ≤ w) :
    R*z^2*envelope a C₀ ≤ gain a C w := by
  have hr : 0 ≤ R := zero_le_one.trans hR
  have hw' : 0 ≤ w := (mul_nonneg hr hz.1).trans hw
  obtain ⟨v,hv,he⟩ := gain_min (C := C) ha hw'
  have h1 : R*z^2 ≤ w := (mul_le_mul_of_nonneg_left
    (by nlinarith [hz.1,hz.2] : z^2 ≤ z) hr).trans hw
  have h2 : R*z^2 ≤ w^2 := by
    apply le_trans _ (pow_le_pow_left₀ (mul_nonneg hr hz.1) hw 2)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  rw [he]
  apply (mul_le_mul_of_nonneg_left (envelope_le ha hc hv.2)
    (mul_nonneg hr (sq_nonneg z))).trans
  rw [mul_add,← mul_assoc,← mul_assoc,mul_comm _ C₀,mul_comm _ a]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul hC h2 (by positivity) (hc.trans hC)) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 ha) (sub_nonneg.mpr hv.2))

/-- A scalar lower integrand on the strip produces a certified diagonal
budget. Neither `c₀` nor the attenuation `z` need be smooth. -/
theorem J_lower (hn : 4 < (n:ℝ)) (ha : 0 ≤ a) (ht : 0 ≤ t) (hh : h ≤ 1)
    (hR : 1 ≤ R) (c₀ z : ℝ → ℝ)
    (hc : ∀ x ∈ Ioo t h, 0 ≤ c₀ x ∧ c₀ x ≤ diagonal P (prob n l r t x))
    (hz : ∀ x ∈ Ioo t h, z x ∈ Icc (0:ℝ) 1 ∧ R*z x ≤ weight d x)
    (hi : IntegrableOn (fun x => R*z x^2*envelope a (c₀ x)*dens n x) (Ioo t h)) :
    (∫ x in Ioo t h, R*z x^2*envelope a (c₀ x)*dens n x) ≤ J n d t h a P l r := by
  let μ := volume.restrict (Ioo t h)
  have hsub : Ioo t h ⊆ Ioo (-1:ℝ) 1 := fun x hx => ⟨by linarith [hx.1],hx.2.trans_le hh⟩
  have hμ : ∀ᵐ x ∂μ, x ∈ Ioo (-1:ℝ) 1 :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hx => hsub hx
  have : IsFiniteMeasure μ := by unfold μ; infer_instance
  have hdg := (parts hn ha d t P l r 0 hμ).1
  have hdens : Continuous (dens n) := (f_cont _ (by linarith)).div_const _
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hdens.continuousOn
  have hhi := hdg.mul_bdd hdens.aestronglyMeasurable
    (hμ.mono fun x hx => hM x (Ioo_subset_Icc_self hx))
  apply setIntegral_mono_on hi hhi measurableSet_Ioo
  intro x hx
  have hpos : 0 ≤ dens n x := by
    have hb' : x ∈ band 1 := by rw [band,sqrt_one]; exact hsub hx
    exact div_nonneg (f_pos zero_lt_one hb').le (normalizer (by linarith)).le
  exact mul_le_mul_of_nonneg_right (gain_lower ha (hc x hx).2 (hc x hx).1 hR
    (hz x hx).1 (hz x hx).2) hpos

end SphericalCovering.SignedIntensity
