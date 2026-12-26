module

public import Mathlib
public import PachNesting

/-! Change of variables for the lightness estimate with the other rows and shifts fixed. -/

@[expose] public section

namespace PachSelection

open Finset MeasureTheory Module

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The center in the chart of the sampled row. -/
def shiftToCenter (s : Bool) (r : ℝ) (a z : X) : X :=
  a - ((if s then 1 else -1 : ℝ) * r) • z

section Jacobian

variable [MeasurableSpace X] [BorelSpace X] {r : ℝ}

private theorem signedScale_ne_zero (s : Bool) (hr : 0 < r) :
    (if s then 1 else -1 : ℝ) * r ≠ 0 :=
  mul_ne_zero (by split <;> norm_num) hr.ne'

theorem measurableEmbedding_shiftToCenter (s : Bool) (hr : 0 < r) (a : X) :
    MeasurableEmbedding (shiftToCenter s r a) :=
  (MeasurableEquiv.subLeft a).measurableEmbedding.comp
    (measurableEmbedding_const_smul₀ (signedScale_ne_zero s hr))

variable [FiniteDimensional ℝ X] (μ : Measure X) [μ.IsAddHaarMeasure]

/-- Both signs have the same pushforward, for any normalization of Haar measure. -/
theorem map_shiftToCenter (s : Bool) (hr : 0 < r) (a : X) :
    μ.map (shiftToCenter s r a) = ENNReal.ofReal ((r ^ finrank ℝ X)⁻¹) • μ := by
  have hs : |(if s then 1 else -1 : ℝ)| = 1 := by split <;> simp
  change μ.map ((fun y => a - y) ∘ (fun z => ((if s then 1 else -1 : ℝ) * r) • z)) = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_addHaar_smul μ (signedScale_ne_zero s hr),
    Measure.map_smul _ (by fun_prop), Measure.map_sub_left_eq_self,
    abs_inv, abs_pow, abs_mul, hs, one_mul, abs_of_pos hr]

theorem measure_preimage_shiftToCenter (s : Bool) (hr : 0 < r) (a : X) (S : Set X) :
    μ (shiftToCenter s r a ⁻¹' S) = ENNReal.ofReal ((r ^ finrank ℝ X)⁻¹) * μ S := by
  rw [← (measurableEmbedding_shiftToCenter s hr a).map_apply, map_shiftToCenter μ s hr,
    smul_apply, smul_eq_mul]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem integral_shiftToCenter (s : Bool) (hr : 0 < r) (a : X) (f : X → F) :
    (∫ z, f (shiftToCenter s r a z) ∂μ) = (r ^ finrank ℝ X)⁻¹ • ∫ v, f v ∂μ := by
  rw [← (measurableEmbedding_shiftToCenter s hr a).integral_map, map_shiftToCenter μ s hr,
    integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]

theorem integral_indicator_shiftToCenter (s : Bool) (hr : 0 < r) (a : X) {S : Set X}
    (hS : MeasurableSet S) (f : X → F) :
    (∫ z, S.indicator f (shiftToCenter s r a z) ∂μ) =
      (r ^ finrank ℝ X)⁻¹ • ∫ v in S, f v ∂μ := by
  rw [integral_shiftToCenter μ s hr, integral_indicator hS]

theorem setIntegral_shiftToCenter (s : Bool) (hr : 0 < r) (a : X) (S : Set X) (f : X → F) :
    (∫ z in shiftToCenter s r a ⁻¹' S, f (shiftToCenter s r a z) ∂μ) =
      (r ^ finrank ℝ X)⁻¹ • ∫ v in S, f v ∂μ := by
  rw [← (measurableEmbedding_shiftToCenter s hr a).setIntegral_map, map_shiftToCenter μ s hr,
    Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]

end Jacobian

variable {ι : Type*} {rows : Finset ι} {sgn : ι → Bool} {u p : ι → ℝ} {w : ι → X}
  {K H : Set X} {G : ι → Set X} {α Δ η : ℝ}

/-- The own shift survives trimming and an extra test `G x`; only the trimmed
body `H`, not this extra test, enters the retained mass. -/
def shiftLightEvent (rows : Finset ι) (sgn : ι → Bool) (u : ι → ℝ) (w : ι → X)
    (H : Set X) (G : ι → Set X) (p : ι → ℝ) (α : ℝ) (x : ι) : Set X :=
  {z | z ∈ H ∧ z ∈ G x ∧ (∑ y ∈ cutoffRows rows sgn u (translatedCell sgn u w H) x
    (shiftToCenter (sgn x) (u x) (w x) z), p y) < α}

theorem shiftLightEvent_eq_preimage {x : ι} (hu : 0 < u x) :
    shiftLightEvent rows sgn u w H G p α x = shiftToCenter (sgn x) (u x) (w x) ⁻¹'
      (cutoffLight rows sgn u (translatedCell sgn u w H) p α x ∩
        translatedCell sgn u w (G x) x) := by
  ext z
  simp only [shiftLightEvent, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff,
    cutoffLight, shiftToCenter, mem_translatedCell_iff hu, and_left_comm, and_comm]

variable [MeasurableSpace X] [BorelSpace X]

theorem measurableSet_shiftLightEvent (hH : MeasurableSet H) {x : ι} (hx : x ∈ rows)
    (hu : 0 < u x) (hG : MeasurableSet (G x)) :
    MeasurableSet (shiftLightEvent rows sgn u w H G p α x) := by
  rw [shiftLightEvent_eq_preimage hu]
  exact ((measurableSet_cutoffLight (fun y _ => measurableSet_translatedCell hH y) hx).inter
    (measurableSet_translatedCell hG x)).preimage
      (measurableEmbedding_shiftToCenter _ hu _).measurable

variable [FiniteDimensional ℝ X] {μ : Measure X} [μ.IsAddHaarMeasure]

/-- The uniform shift on `K` gives exactly the center integral in
`translatedCell_light_integral_le`, with `V = μ.real K`. -/
theorem shiftLightEvent_prob_sum_eq (hK : MeasurableSet K) (hHK : H ⊆ K)
    (hu : ∀ x ∈ rows, 0 < u x) (hG : ∀ x ∈ rows, MeasurableSet (G x)) :
    (∑ x ∈ rows, p x * (Δ / u x) * (ProbabilityTheory.cond μ K).real
      (shiftLightEvent rows sgn u w H G p α x)) =
    ∑ x ∈ rows, p x * ∫ v in cutoffLight rows sgn u (translatedCell sgn u w H) p α x,
      (translatedCell sgn u w (G x) x).indicator
        (fun _ => Δ / u x * (μ.real K * u x ^ finrank ℝ X)⁻¹) v ∂μ := by
  refine sum_congr rfl fun x hx => ?_
  have hsub : shiftLightEvent rows sgn u w H G p α x ⊆ K := fun _ hz => hHK hz.1
  have hux := hu x hx
  rw [setIntegral_indicator (measurableSet_translatedCell (hG x hx) x), setIntegral_const,
    smul_eq_mul, measureReal_def, ProbabilityTheory.cond_apply hK, Set.inter_eq_self_of_subset_right hsub,
    shiftLightEvent_eq_preimage hux, measure_preimage_shiftToCenter μ _ hux,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), mul_inv]
  simp only [measureReal_def, mul_assoc, mul_comm, mul_left_comm]

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Integrability on the row span by transporting Haar measure along the
coordinate equivalence. No choice of Euclidean volume normalization is needed. -/
theorem integrable_projectiveDensity (B : X →ₗ[ℝ] Y) (hB : Function.Injective B) :
    Integrable (fun v => (Real.sqrt (1 + ‖B v‖ ^ 2) ^ (finrank ℝ X + 1))⁻¹) μ := by
  let : MeasurableSpace B.range := borel _
  let : BorelSpace B.range := ⟨rfl⟩
  let e := (LinearEquiv.ofInjective B hB).toContinuousLinearEquiv
  let := e.isAddHaarMeasure_map μ
  have hdim : (finrank ℝ B.range : ℝ) < ((finrank ℝ X + 1 : ℕ) : ℝ) := by
    rw [← e.toLinearEquiv.finrank_eq]
    exact_mod_cast Nat.lt_succ_self _
  have hi := integrable_rpow_neg_one_add_norm_sq (μ := μ.map e) hdim
  refine (e.toHomeomorph.toMeasurableEquiv.measurableEmbedding.integrable_map_iff.mp hi).congr
    (Filter.Eventually.of_forall fun v => ?_)
  change (1 + ‖B v‖ ^ 2) ^ (-((finrank ℝ X + 1 : ℕ) : ℝ) / 2) =
    (Real.sqrt (1 + ‖B v‖ ^ 2) ^ (finrank ℝ X + 1))⁻¹
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity),
    ← Real.rpow_neg (by positivity)]
  congr 1
  ring

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
/-- Comparing projective heights under a small shift does not require choosing
a unit normal or even an inner product on the row span. -/
theorem shiftToCenter_height_le (B : X →ₗ[ℝ] Y) {a v : X} {r : ℝ} {s : Bool}
    (hr : Real.sqrt (1 + ‖B a‖ ^ 2) = r) (hη : 0 ≤ η)
    (hz : ‖B (((if s then 1 else -1 : ℝ) / r) • (a - v))‖ ≤ η) :
    Real.sqrt (1 + ‖B v‖ ^ 2) ≤ (1 + η) * r := by
  have hr0 : 0 < r := by rw [← hr]; positivity
  have hr2 : r ^ 2 = 1 + ‖B a‖ ^ 2 := by rw [← hr, Real.sq_sqrt (by positivity)]
  have hb : ‖B a‖ ≤ r := by rw [← hr]; exact Real.le_sqrt_of_sq_le (by linarith)
  have hs : |(if s then 1 else -1 : ℝ)| = 1 := by split <;> simp
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hr0, hs, one_div,
    inv_mul_le_iff₀ hr0] at hz
  have hv : ‖B v‖ ≤ ‖B a‖ + r * η := by
    calc
      _ = ‖B a - B (a - v)‖ := by rw [map_sub, sub_sub_cancel]
      _ ≤ _ := (norm_sub_le ..).trans (add_le_add_right hz _)
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hv 2,
    mul_le_mul_of_nonneg_right hb (mul_nonneg hr0.le hη)]

/-- The weighted lightness bound before changing variables. -/
theorem shiftLightEvent_prob_sum_le (B : X →ₗ[ℝ] Y) (hB : Function.Injective B)
    (hw : ∀ x ∈ rows, Real.sqrt (1 + ‖B (w x)‖ ^ 2) = u x)
    (hp : ∀ x ∈ rows, 0 ≤ p x) (hα : 0 < α) (hΔ : 0 ≤ Δ) (hη : 0 ≤ η)
    (hK : MeasurableSet K) (hV : 0 < μ.real K) (hH : MeasurableSet H) (hHK : H ⊆ K) :
    (∑ x ∈ rows, p x * (Δ / u x) * (ProbabilityTheory.cond μ K).real
      (shiftLightEvent rows sgn u w H (fun _ => {z | ‖B z‖ ≤ η}) p α x)) ≤
    2 * α * (Δ * (1 + η) ^ (finrank ℝ X + 1) / μ.real K) *
      ∫ v, (Real.sqrt (1 + ‖B v‖ ^ 2) ^ (finrank ℝ X + 1))⁻¹ ∂μ := by
  have hu (x : ι) (hx : x ∈ rows) : 0 < u x := by rw [← hw x hx]; positivity
  have hG : MeasurableSet {z | ‖B z‖ ≤ η} :=
    isClosed_le B.continuous_of_finiteDimensional.norm continuous_const |>.measurableSet
  rw [shiftLightEvent_prob_sum_eq hK hHK hu (fun _ _ => hG)]
  refine translatedCell_light_integral_le hp hα hu hH (fun x _ => measurableSet_translatedCell hG x)
    hΔ hV hη (fun v => ?_) (integrable_projectiveDensity B hB) ?_
  · positivity
  · intro x hx v hv
    exact shiftToCenter_height_le B (hw x hx) hη (s := sgn x) hv

section Ball

open scoped ENNReal Pointwise

private theorem lintegral_abs_pow_cutoff (k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (∫⁻ t : ℝ, if |t| ≤ r then ENNReal.ofReal (|t| ^ k) else 0) =
      ENNReal.ofReal (2 * (r ^ (k + 1) / (k + 1 : ℝ))) := by
  let g := (Set.Iic r).indicator (fun t : ℝ => t ^ k)
  have hi : Integrable (fun t : ℝ => g |t|) := by
    have he : (fun t : ℝ => g |t|) =
        (Set.Icc (-r) r).indicator (fun t : ℝ => |t| ^ k) := by
      ext t
      simp only [g, Set.indicator, Set.mem_Iic, abs_le, Set.mem_Icc]
    rw [he, integrable_indicator_iff measurableSet_Icc]
    exact (show Continuous (fun t : ℝ => |t| ^ k) by fun_prop).integrableOn_Icc
  have hn : 0 ≤ᵐ[volume] (fun t : ℝ => g |t|) := by
    refine Filter.Eventually.of_forall fun t => ?_
    simp only [Pi.zero_apply, g, Set.indicator]
    split <;> positivity
  rw [show (fun t : ℝ => if |t| ≤ r then ENNReal.ofReal (|t| ^ k) else 0) =
      (fun t : ℝ => ENNReal.ofReal (g |t|)) by
        ext t
        by_cases h : |t| ≤ r <;> simp [g, h],
    ← ofReal_integral_eq_lintegral_ofReal hi hn, integral_comp_abs (f := g)]
  unfold g
  rw [setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic,
    ← intervalIntegral.integral_of_le hr, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]

/-- The projective integral is half the dimension times the volume of the unit
ball in row coordinates. Slice by the last coordinate `t` and write the other
coordinates as `t • v`; Tonelli then integrates `|t|^k` along each line. -/
theorem integral_projectiveDensity (B : X →ₗ[ℝ] Y) (hB : Function.Injective B) :
    (∫ v, (Real.sqrt (1 + ‖B v‖ ^ 2) ^ (finrank ℝ X + 1))⁻¹ ∂μ) =
      ((finrank ℝ X : ℝ) + 1) / 2 * (μ.prod (volume : Measure ℝ)).real
        {q : X × ℝ | q.2 ^ 2 + ‖B q.1‖ ^ 2 ≤ 1} := by
  let k := finrank ℝ X
  let R (v : X) := (Real.sqrt (1 + ‖B v‖ ^ 2))⁻¹
  let C := {q : X × ℝ | q.2 ^ 2 + ‖B q.1‖ ^ 2 ≤ 1}
  let f (t : ℝ) (v : X) := if |t| ≤ R v then ENNReal.ofReal (|t| ^ k) else 0
  have hc := B.continuous_of_finiteDimensional
  have hR : Continuous R := by unfold R; fun_prop (disch := intro v; positivity)
  have hm : MeasurableSet C := isClosed_le (by fun_prop) continuous_const |>.measurableSet
  have hf : Measurable (Function.uncurry f) := by
    unfold Function.uncurry f
    exact Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) (by fun_prop) measurable_const
  have hsec (t : ℝ) (ht : t ≠ 0) :
      μ ((fun x => (x, t)) ⁻¹' C) = ∫⁻ v, f t v ∂μ := by
    have he : (fun x => (x, t)) ⁻¹' C = t • {v | |t| ≤ R v} := by
      have he' (v : X) : (t • v, t) ∈ C ↔ |t| ≤ R v := by
        simp only [C, Set.mem_ofPred_eq, R, map_smul, norm_smul, Real.norm_eq_abs, mul_pow,
          sq_abs, le_inv_comm₀ (abs_pos.mpr ht) (by positivity : 0 < Real.sqrt (1 + ‖B v‖ ^ 2)),
          Real.sqrt_le_iff, inv_nonneg.mpr (abs_nonneg t), true_and, inv_pow]
        rw [← one_div, le_div_iff₀ (by positivity : 0 < t ^ 2)]
        ring_nf
      ext x
      rw [Set.mem_preimage, Set.mem_smul_set]
      constructor
      · intro hx
        refine ⟨t⁻¹ • x, (he' _).mp ?_, smul_inv_smul₀ ht _⟩
        rwa [smul_inv_smul₀ ht]
      · rintro ⟨v, hv, rfl⟩
        exact (he' v).mpr hv
    rw [he, μ.addHaar_smul, abs_pow, ← setLIntegral_const,
      ← lintegral_indicator (measurableSet_le measurable_const hR.measurable)]
    rfl
  have ht : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
  have hr (v : X) : 0 ≤ R v := by unfold R; positivity
  have hi : Integrable (fun v => 2 * (R v ^ (k + 1) / (k + 1 : ℝ))) μ := by
    simp only [R, inv_pow]
    exact ((integrable_projectiveDensity B hB).div_const _).const_mul _
  have hv : (μ.prod (volume : Measure ℝ)).real C =
      ∫ v, 2 * (R v ^ (k + 1) / (k + 1 : ℝ)) ∂μ := by
    rw [measureReal_def, Measure.prod_apply_symm hm,
      lintegral_congr_ae (ht.mono hsec), lintegral_lintegral_swap hf.aemeasurable,
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun v => ?_)
        hi.aestronglyMeasurable]
    · exact congrArg ENNReal.toReal (lintegral_congr fun v => lintegral_abs_pow_cutoff k (hr v))
    · change 0 ≤ 2 * (R v ^ (k + 1) / (k + 1 : ℝ))
      have := hr v
      positivity
  rw [hv, integral_const_mul, integral_div]
  simp only [R, inv_pow, k]
  field_simp

/-- The ball-volume version of the lightness estimate. Multiplying the volume
in row coordinates by the row volume factor `Δ` gives the ambient ball volume. -/
theorem shiftLightEvent_prob_sum_le_ball (B : X →ₗ[ℝ] Y) (hB : Function.Injective B)
    (hw : ∀ x ∈ rows, Real.sqrt (1 + ‖B (w x)‖ ^ 2) = u x)
    (hp : ∀ x ∈ rows, 0 ≤ p x) (hα : 0 < α) (hΔ : 0 ≤ Δ) (hη : 0 ≤ η)
    (hK : MeasurableSet K) (hV : 0 < μ.real K) (hH : MeasurableSet H) (hHK : H ⊆ K) :
    (∑ x ∈ rows, p x * (Δ / u x) * (ProbabilityTheory.cond μ K).real
      (shiftLightEvent rows sgn u w H (fun _ => {z | ‖B z‖ ≤ η}) p α x)) ≤
    α * (1 + η) ^ (finrank ℝ X + 1) * ((finrank ℝ X : ℝ) + 1) *
      (Δ * (μ.prod (volume : Measure ℝ)).real {q : X × ℝ | q.2 ^ 2 + ‖B q.1‖ ^ 2 ≤ 1}) /
      μ.real K := by
  refine (shiftLightEvent_prob_sum_le B hB hw hp hα hΔ hη hK hV hH hHK).trans_eq ?_
  rw [integral_projectiveDensity B hB]
  ring

end Ball

section Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- In orthonormal coordinates on the row span, `|det B|` cancels the
coordinate distortion in the ball volume. -/
theorem det_mul_projectiveBall_volume (B : E →ₗ[ℝ] E) (hB : Function.Injective B) :
    |B.det| * (volume.prod (volume : Measure ℝ)).real
      {q : E × ℝ | q.2 ^ 2 + ‖B q.1‖ ^ 2 ≤ 1} =
    volume.real (Metric.closedBall (0 : WithLp 2 (E × ℝ)) 1) := by
  let C := {q : E × ℝ | q.2 ^ 2 + ‖B q.1‖ ^ 2 ≤ 1}
  let L := B.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
  let D := Metric.closedBall (0 : WithLp 2 (E × ℝ)) 1
  have he : L '' C = WithLp.toLp 2 ⁻¹' D := by
    have hm (x : E) (t : ℝ) : WithLp.toLp 2 (B x, t) ∈ D ↔ (x, t) ∈ C := by
      unfold D
      rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) zero_le_one,
        WithLp.prod_norm_sq_eq_of_L2, one_pow]
      change ‖B x‖ ^ 2 + ‖t‖ ^ 2 ≤ 1 ↔ t ^ 2 + ‖B x‖ ^ 2 ≤ 1
      rw [Real.norm_eq_abs, sq_abs, add_comm]
    ext ⟨y, t⟩
    constructor
    · rintro ⟨⟨x, s⟩, hx, heq⟩
      rw [← heq]
      exact (hm x s).mpr hx
    · obtain ⟨x, rfl⟩ := (LinearMap.injective_iff_surjective.mp hB) y
      exact fun hy => ⟨(x, t), (hm x t).mp hy, rfl⟩
  have hm := (WithLp.volume_preserving_toLp E ℝ).measure_preimage
    (s := D) measurableSet_closedBall.nullMeasurableSet
  rw [← he] at hm
  change ((volume : Measure E).prod (volume : Measure ℝ)) (L '' C) = volume D at hm
  rw [Measure.addHaar_image_linearMap, show L.det = B.det by
    unfold L
    rw [LinearMap.det_prodMap, LinearMap.det_id, mul_one]] at hm
  simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)] using
    congrArg ENNReal.toReal hm

/-- The §4.3 estimate with `B` expressed in orthonormal coordinates on its
span, `d = finrank ℝ E + 1`, and `κ_d` the Euclidean unit ball volume. -/
theorem shiftLightEvent_prob_sum_le_euclidean {w : ι → E} {K H : Set E}
    (B : E →ₗ[ℝ] E) (hB : Function.Injective B)
    (hw : ∀ x ∈ rows, Real.sqrt (1 + ‖B (w x)‖ ^ 2) = u x)
    (hp : ∀ x ∈ rows, 0 ≤ p x) (hα : 0 < α) (hη : 0 ≤ η)
    (hK : MeasurableSet K) (hV : 0 < volume.real K) (hH : MeasurableSet H) (hHK : H ⊆ K) :
    (∑ x ∈ rows, p x * (|B.det| / u x) * (ProbabilityTheory.cond volume K).real
      (shiftLightEvent rows sgn u w H (fun _ => {z | ‖B z‖ ≤ η}) p α x)) ≤
    α * (1 + η) ^ (finrank ℝ E + 1) * ((finrank ℝ E : ℝ) + 1) *
      volume.real (Metric.closedBall (0 : WithLp 2 (E × ℝ)) 1) / volume.real K := by
  rw [← det_mul_projectiveBall_volume B hB]
  exact shiftLightEvent_prob_sum_le_ball B hB hw hp hα (abs_nonneg _) hη hK hV hH hHK

end Euclidean

end PachSelection
