module

public import FrameProbability
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

@[expose] public section

/-! # Gaussian completion of a freed chamber coordinate

Split a standard Gaussian into an independent axial normal and transverse
Gaussian. Polar coordinates in the latter space separate the transverse
direction from the pair (transverse radius, axial normal). It is this pair,
not just the axial normal, that must be averaged for an angular completion.
-/

noncomputable section
namespace SphericalCovering.FrameProbability
open Module MeasureTheory ProbabilityTheory Set Metric
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

namespace Axial

def axialDensity (d : ℕ) (r : ℝ) :=
  ENNReal.ofReal (Real.exp (-(1/2 : ℝ) * r^2) / (Real.pi / (1/2)) ^ ((d : ℝ)/2))

private lemma density_measurable (d : ℕ) : Measurable (axialDensity d) := by
  unfold axialDensity
  fun_prop

open Complex in
theorem gaussian_density : stdGaussian E = (volume : Measure E).withDensity
    (fun x => axialDensity (finrank ℝ E) ‖x‖) := by
  have hi : Integrable (fun x : E => Real.exp (-(1/2 : ℝ) * ‖x‖^2)) := by
    apply Integrable.of_integral_ne_zero
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num : (0:ℝ) < 1/2)]
    positivity
  let c := (Real.pi / (1/2)) ^ ((finrank ℝ E : ℝ)/2)
  have : IsFiniteMeasure ((volume : Measure E).withDensity
      (fun x => axialDensity (finrank ℝ E) ‖x‖)) :=
    isFiniteMeasure_withDensity_ofReal (hi.div_const c).hasFiniteIntegral
  symm
  apply Measure.ext_of_charFun
  funext w
  rw [charFun_stdGaussian, charFun_apply, integral_withDensity_eq_integral_toReal_smul
    (show Measurable (fun x : E => axialDensity (finrank ℝ E) ‖x‖) from
      (density_measurable _).comp measurable_norm)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hc : (c : ℂ) = ((Real.pi : ℂ) / (1/2)) ^ ((finrank ℝ E : ℂ)/2) := by
    unfold c
    rw [Complex.ofReal_cpow (by positivity)]
    norm_num
  calc
    _ = ∫ x : E, exp (-(1/2 : ℂ) * ‖x‖^2 + I * ⟪w,x⟫) / c := by
      apply integral_congr_ae
      filter_upwards with x
      rw [axialDensity, ENNReal.toReal_ofReal (by positivity)]
      simp only [real_smul, ofReal_div, ofReal_exp,
        ofReal_mul, ofReal_neg, ofReal_pow, ofReal_one, ofReal_ofNat, exp_add,
        real_inner_comm w x]
      rw [mul_comm I, div_mul_eq_mul_div]
    _ = _ := by
      rw [integral_div, GaussianFourier.integral_cexp_neg_mul_sq_norm_add
        (by norm_num : 0 < (1/2 : ℂ).re), ← hc, mul_div_cancel_left₀ _
          (by unfold c; exact ofReal_ne_zero.mpr (by positivity)), I_sq]
      congr 1
      ring

/-- Recombining an independent standard transverse Gaussian and axial normal. -/
theorem gaussian_split {u : E} (hu : ‖u‖ = 1) :
    MeasurePreserving (fun p : (ℝ ∙ u)ᗮ × ℝ => (p.1 : E) + p.2 • u)
      ((stdGaussian (ℝ ∙ u)ᗮ).prod (gaussianReal 0 1)) (stdGaussian E) := by
  let K := (ℝ ∙ u)ᗮ
  let A (p : K × ℝ) := (p.1 : E) + p.2 • u
  have ha : Measurable A := by unfold A; fun_prop
  refine ⟨ha, ?_⟩
  change Measure.map A _ = _
  apply Measure.ext_of_charFun
  funext w
  let a := ⟪u,w⟫
  let z : K := ⟨w - a • u, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
    simp [a])⟩
  have hn : ‖z‖^2 + a^2 = ‖w‖^2 := by
    change ‖w - a • u‖^2 + a^2 = _
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs,
      real_inner_smul_right, real_inner_comm u w]
    unfold a
    ring
  have hz (x : K) : ⟪x,z⟫ = ⟪(x : E), w⟫ := by
    change ⟪(x : E), w - a • u⟫ = _
    rw [inner_sub_right, real_inner_smul_right, real_inner_comm u (x : E),
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp x.property, mul_zero, sub_zero]
  rw [charFun_apply, integral_map ha.aemeasurable (by fun_prop)]
  calc
    _ = charFun (stdGaussian K) z * charFun (gaussianReal 0 1) a := by
      rw [charFun_apply, charFun_apply_real, ← integral_prod_mul]
      apply integral_congr_ae
      filter_upwards with p
      unfold A
      rw [inner_add_left, real_inner_smul_left, Complex.ofReal_add, Complex.ofReal_mul,
        add_mul, Complex.exp_add, hz, mul_comm (p.2 : ℂ)]
    _ = _ := by
      rw [charFun_stdGaussian, charFun_gaussianReal, charFun_stdGaussian, ← Complex.exp_add,
        ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← hn]
      simp only [Complex.ofReal_add, NNReal.coe_one, Complex.ofReal_one, Complex.ofReal_zero]
      congr 1
      ring
variable (E)

private abbrev Dir := sphere (0 : E) 1
abbrev Radius := Ioi (0 : ℝ)

private def polar (p : Dir E × Radius) : E := p.2.val • p.1.val

private theorem polar_gaussian [Nontrivial E] :
    ∃ (ν : Measure (Dir E)) (ρ : Measure Radius), IsProbabilityMeasure ν ∧
      IsProbabilityMeasure ρ ∧ MeasurePreserving (polar E) (ν.prod ρ) (stdGaussian E) := by
  let σ := (volume : Measure E).toSphere
  let m := Measure.volumeIoiPow (finrank ℝ E - 1)
  let d := fun r : Radius => axialDensity (finrank ℝ E) r.val
  have hd : Measurable d := (density_measurable _).comp measurable_subtype_coe
  have hp : MeasurePreserving (polar E) (σ.prod m) volume := by
    have he := MeasurePreserving.symm (homeomorphUnitSphereProd E).toMeasurableEquiv
      (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
    have hv : MeasurePreserving (Subtype.val : ({0}ᶜ : Set E) → E)
        (volume.comap Subtype.val) volume := by
      refine ⟨measurable_subtype_coe, ?_⟩
      rw [map_comap_subtype_coe (measurableSet_singleton _).compl, restrict_compl_singleton]
    convert hv.comp he using 1
    funext p
    exact (homeomorphUnitSphereProd_symm_apply_coe E p).symm
  have hw : (σ.prod (m.withDensity d)).map (polar E) = stdGaussian E := by
    rw [prod_withDensity_right hd, gaussian_density]
    ext s hs
    rw [Measure.map_apply hp.measurable hs, withDensity_apply _ (hp.measurable hs),
      withDensity_apply _ hs, ← hp.map_eq, setLIntegral_map hs
        (show Measurable (fun x : E => axialDensity (finrank ℝ E) ‖x‖) from
          (density_measurable _).comp measurable_norm) hp.measurable]
    apply lintegral_congr
    intro p
    have hu : ‖p.1.val‖ = 1 := mem_sphere_zero_iff_norm.mp p.1.property
    simp only [polar, norm_smul, Real.norm_eq_abs,
      abs_of_pos p.2.property, hu, mul_one, d]
  have hσ : σ univ ≠ 0 := mt Measure.measure_univ_eq_zero.mp
    (Measure.toSphere_ne_zero volume)
  have hfin : σ univ ≠ ∞ := measure_ne_top _ _
  have hm := congrArg (fun μ : Measure E => μ univ) hw
  simp only [Measure.map_apply hp.measurable MeasurableSet.univ, preimage_univ,
    measure_univ] at hm
  rw [← univ_prod_univ, Measure.prod_prod] at hm
  refine ⟨(σ univ)⁻¹ • σ, σ univ • m.withDensity d, ⟨?_⟩, ⟨?_⟩, hp.measurable, ?_⟩
  · exact ENNReal.inv_mul_cancel hσ hfin
  · exact hm
  · rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
      ENNReal.inv_mul_cancel hσ hfin, one_smul, hw]

/-- Tonelli on indicators gives equality of measures before integrating the
real-valued test. This also handles nonintegrable tests in `AxialLaw`. -/
private lemma slice {D P : Type*} [MeasurableSpace D] [MeasurableSpace P]
    {ν : Measure D} {ρ : Measure P} [IsProbabilityMeasure ρ]
    {s : Set (D × P)} (hs : MeasurableSet s) {g : D → ℝ} (hg : Measurable g) :
    (∫ z in s, g z.1 ∂ν.prod ρ) = ∫ y, ρ.real (Prod.mk y ⁻¹' s) * g y ∂ν := by
  let w (y : D) := ρ (Prod.mk y ⁻¹' s)
  have hw : Measurable w := measurable_measure_prodMk_left hs
  have he : ((ν.prod ρ).restrict s).map Prod.fst = ν.withDensity w := by
    ext a ha
    rw [Measure.map_apply measurable_fst ha, Measure.restrict_apply (measurable_fst ha),
      Measure.prod_apply ((measurable_fst ha).inter hs), withDensity_apply _ ha,
      ← lintegral_indicator ha]
    apply lintegral_congr
    intro y
    by_cases hy : y ∈ a
    · simp [hy, w, preimage_inter, Function.comp_def, ← preimage_comp]
    · simp [hy, preimage_inter, Function.comp_def, ← preimage_comp]
  rw [← integral_map measurable_fst.aemeasurable hg.aestronglyMeasurable, he,
    integral_withDensity_eq_integral_toReal_smul hw
      (Filter.Eventually.of_forall fun _ => measure_lt_top _ _)]
  rfl

variable {E} {n : ℕ}

def direction (u x : E) := NormedSpace.normalize (x - ⟪u,x⟫ • u)

def window (b : Basis (Fin n) ℝ E) (i : Fin n) (y : E) : Set (Radius × ℝ) :=
  {p | 0 < p.1.val * b.equivFun y i + p.2}

/-- The completion probability averages over both radius and axial normal. -/
def completion (ρ : Measure Radius) (b : Basis (Fin n) ℝ E) (i : Fin n) (x : E) :=
  (ρ.prod (gaussianReal 0 1)).real (window b i (direction (b i) x))

variable (ρ : Measure Radius) [IsProbabilityMeasure ρ] (b : Basis (Fin n) ℝ E) (i : Fin n)

lemma completion_measurable : Measurable (completion ρ b i) := by
  have hc : Continuous fun y => b.equivFun y i :=
    (continuous_apply i).comp b.equivFunL.continuous
  have hd : Measurable (direction (b i)) := by
    unfold direction NormedSpace.normalize
    fun_prop
  have hs : MeasurableSet {z : E × Radius × ℝ |
      0 < z.2.1.val * b.equivFun (direction (b i) z.1) i + z.2.2} :=
    measurableSet_lt measurable_const
      ((measurable_snd.fst.subtype_coe.mul
        (hc.measurable.comp (hd.comp measurable_fst))).add measurable_snd.snd)
  exact (measurable_measure_prodMk_left (ν := ρ.prod (gaussianReal 0 1)) hs).ennreal_toReal

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma completion_pos (x : E) : 0 < completion ρ b i x := by
  let y := direction (b i) x
  have hc : Continuous (fun p : Radius × ℝ => p.1.val * b.equivFun y i + p.2) := by fun_prop
  have hs : MeasurableSet (window b i y) := (isOpen_lt continuous_const hc).measurableSet
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  change (ρ.prod (gaussianReal 0 1)) (window b i y) ≠ 0
  rw [Measure.prod_apply hs, ← pos_iff_ne_zero,
    lintegral_pos_iff_support (measurable_measure_prodMk_left hs)]
  refine lt_of_lt_of_le (show 0 < ρ univ by simp) (measure_mono ?_)
  intro r _
  change gaussianReal 0 1 (Prod.mk r ⁻¹' window b i y) ≠ 0
  have he : Prod.mk r ⁻¹' window b i y = Ioi (-(r.val * b.equivFun y i)) := by
    ext a
    change 0 < (r : ℝ) * b.equivFun y i + a ↔ -(r.val * b.equivFun y i) < a
    rw [add_comm, neg_lt_iff_pos_add]
  rw [he]
  intro hz
  exact isOpen_Ioi.measure_ne_zero volume nonempty_Ioi
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero hz)

section Geometry
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private def assemble (u y : E) (p : Radius × ℝ) := p.1.val • y + p.2 • u

private lemma direction_assemble {u y : E} (hu : ‖u‖ = 1) (hy : ‖y‖ = 1)
    (ho : ⟪u,y⟫ = 0) (p : Radius × ℝ) :
    direction u (assemble u y p) = y := by
  unfold direction assemble
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, ho, mul_zero,
    zero_add, real_inner_self_eq_norm_sq, hu, one_pow, mul_one, add_sub_cancel_right,
    NormedSpace.normalize_smul_of_pos p.1.property, NormedSpace.normalize_eq_self_of_norm_eq_one hy]

private lemma freed_assemble (y : E) (p : Radius × ℝ) :
    assemble (b i) y p ∈ basisFreed b i ↔ y ∈ basisFreed b i := by
  have he (j : Fin n) (hj : j ≠ i) :
      0 < b.equivFun (assemble (b i) y p) j ↔ 0 < b.equivFun y j := by
    simp only [assemble, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Basis.equivFun_self, ite_eq_right (Ne.symm hj), mul_zero, add_zero]
    exact mul_pos_iff_of_pos_left p.1.property
  exact ⟨fun h j hj => (he j hj).mp (h j hj), fun h j hj => (he j hj).mpr (h j hj)⟩

private lemma interior_assemble (y : E) (p : Radius × ℝ) :
    assemble (b i) y p ∈ basisInterior b ↔ y ∈ basisFreed b i ∧ p ∈ window b i y := by
  have he : 0 < b.equivFun (assemble (b i) y p) i ↔ p ∈ window b i y := by
    simp only [assemble, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Basis.equivFun_self, ite_true, mul_one, window, Set.mem_ofPred_eq]
  rw [← freed_assemble b i y p, ← he]
  exact ⟨fun h => ⟨fun j _ => h j, h i⟩, fun h j =>
    if hj : j = i then hj.symm ▸ h.2 else h.1 j hj⟩

private def testWindow (t : ℝ) : Set (Radius × ℝ) :=
  {p | t * Real.sqrt (p.1.val^2 + p.2^2) ≤ p.2}

private lemma hit_assemble {u y : E} (hu : ‖u‖ = 1) (hy : ‖y‖ = 1)
    (ho : ⟪u,y⟫ = 0) (p : Radius × ℝ) (t : ℝ) :
    assemble u y p ∈ hit t u ↔ p ∈ testWindow t := by
  have hn : ‖assemble u y p‖^2 = p.1.val^2 + p.2^2 := by
    rw [assemble, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm u y, ho, norm_smul, norm_smul, hu, hy, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs]
    ring
  change t * ‖assemble u y p‖ ≤ ⟪u, assemble u y p⟫ ↔ _
  rw [← Real.sqrt_sq (norm_nonneg (assemble u y p)), hn]
  simp only [assemble, inner_add_right, real_inner_smul_right, ho,
    real_inner_self_eq_norm_sq, hu, one_pow, mul_zero, zero_add, mul_one, testWindow, mem_ofPred_eq]

end Geometry

/-- Disintegration on the actual cones. Only the representation of the
ambient measure as an independent product is required. -/
private theorem product_law {D : Type*} [MeasurableSpace D] {ν : Measure D}
    [IsProbabilityMeasure ν] {μ : Measure E} (hu : ‖b i‖ = 1) (t : ℝ)
    (Y : D → E) (hY : Measurable Y) (hy : ∀ d, ‖Y d‖ = 1)
    (ho : ∀ d, ⟪b i, Y d⟫ = 0)
    (hA : MeasurePreserving (fun z : D × Radius × ℝ => assemble (b i) (Y z.1) z.2)
      (ν.prod (ρ.prod (gaussianReal 0 1))) μ) :
    AxialLaw μ b i t (μ.real (hit t (b i))) (completion ρ b i) := by
  let P := ρ.prod (gaussianReal 0 1)
  let A (z : D × Radius × ℝ) := assemble (b i) (Y z.1) z.2
  let q (d : D) := P.real (window b i (Y d))
  have hdir (d : D) : direction (b i) (Y d) = Y d := by
    unfold direction
    rw [ho, zero_smul, sub_zero, NormedSpace.normalize_eq_self_of_norm_eq_one (hy d)]
  have hq : Measurable q := by
    have he : q = completion ρ b i ∘ Y := by
      funext d
      simp only [Function.comp_apply, completion, hdir, q, P]
    rw [he]
    exact (completion_measurable ρ b i).comp hY
  have hQA (z : D × Radius × ℝ) : completion ρ b i (A z) = q z.1 := by
    unfold completion A
    rw [direction_assemble hu (hy _) (ho _)]
  have hm : (ν.prod P).map A = μ := hA.map_eq
  have ha : Measurable A := hA.measurable
  have hsA (s : Set E) (htr : transverse (b i) s)
      (hrad : ∀ x : E, ∀ a : ℝ, 0 < a → (a • x ∈ s ↔ x ∈ s)) (d : D) (p : Radius × ℝ) :
      A (d,p) ∈ s ↔ Y d ∈ s :=
    (htr _ _).trans (hrad _ _ p.1.property)
  refine ⟨Filter.Eventually.of_forall (completion_pos ρ b i), completion_measurable ρ b i,
    ?_, ?_⟩
  · intro s hs htr hrad f hf
    have hi := (open_basisInterior b).measurableSet.inter hs
    have hr := (open_basisFreed b i).measurableSet.inter hs
    have hq' := completion_measurable ρ b i
    rw [← hm, setIntegral_map (f := fun x => f (completion ρ b i x)) hi
      (hf.comp hq').aestronglyMeasurable ha.aemeasurable,
      setIntegral_map (f := fun x => completion ρ b i x * f (completion ρ b i x)) hr
        (hq'.mul (hf.comp hq')).aestronglyMeasurable ha.aemeasurable]
    simp only [hQA]
    rw [slice (ha hi) (show Measurable fun d => f (q d) from hf.comp hq),
      slice (ha hr) (show Measurable fun d => q d * f (q d) from hq.mul (hf.comp hq))]
    apply integral_congr_ae
    filter_upwards with d
    have he (p : Radius × ℝ) : A (d,p) ∈ basisInterior b ↔
        Y d ∈ basisFreed b i ∧ p ∈ window b i (Y d) := interior_assemble b i _ _
    have hf' (p : Radius × ℝ) : A (d,p) ∈ basisFreed b i ↔
        Y d ∈ basisFreed b i := freed_assemble b i _ _
    have h₁ : Prod.mk d ⁻¹' (A ⁻¹' (basisInterior b ∩ s)) =
        {p | (Y d ∈ basisFreed b i ∧ p ∈ window b i (Y d)) ∧ Y d ∈ s} := by
      ext p
      exact and_congr (he p) (hsA s htr hrad d p)
    have h₂ : Prod.mk d ⁻¹' (A ⁻¹' (basisFreed b i ∩ s)) =
        {p | Y d ∈ basisFreed b i ∧ Y d ∈ s} := by
      ext p
      exact and_congr (hf' p) (hsA s htr hrad d p)
    rw [h₁, h₂]
    by_cases hd : Y d ∈ basisFreed b i <;> by_cases hds : Y d ∈ s <;>
      simp [hd, hds, q]
  · intro s hs htr hrad
    let T := Y ⁻¹' (basisFreed b i ∩ s)
    have he : A ⁻¹' ((basisFreed b i ∩ hit t (b i)) ∩ s) = T ×ˢ testWindow t := by
      ext ⟨d,p⟩
      change (A (d,p) ∈ basisFreed b i ∧ A (d,p) ∈ hit t (b i)) ∧ A (d,p) ∈ s ↔
        (Y d ∈ basisFreed b i ∧ Y d ∈ s) ∧ p ∈ testWindow t
      rw [hsA s htr hrad]
      unfold A
      rw [freed_assemble, hit_assemble hu (hy d) (ho d)]
      tauto
    have hr : A ⁻¹' (basisFreed b i ∩ s) = T ×ˢ univ := by
      ext ⟨d,p⟩
      exact (and_congr (freed_assemble b i _ _) (hsA s htr hrad d p)).trans
        (and_iff_left (mem_univ p)).symm
    have ht : A ⁻¹' hit t (b i) = univ ×ˢ testWindow t := by
      ext ⟨d,p⟩
      exact (hit_assemble hu (hy d) (ho d) p t).trans (and_iff_right (mem_univ d)).symm
    have hf := (open_basisFreed b i).measurableSet
    have hh := hit_measurable t (b i)
    unfold Measure.real
    rw [← hm, Measure.map_apply ha ((hf.inter hh).inter hs), Measure.map_apply ha hh,
      Measure.map_apply ha (hf.inter hs), he, hr, ht, Measure.prod_prod, Measure.prod_prod,
      Measure.prod_prod, measure_univ, measure_univ, one_mul, mul_one, ENNReal.toReal_mul,
      mul_comm]

/-- Positive radial marginal of a transverse standard Gaussian. -/
def gaussianRadius (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] : Measure Radius :=
  ((stdGaussian F).map norm).comap Subtype.val

/-- Angular completion for the standard Gaussian, as opposed to the
one-dimensional normal tail at the unnormalized boundary point. -/
def gaussianCompletion (b : Basis (Fin n) ℝ E) (i : Fin n) : E → ℝ :=
  completion (gaussianRadius (ℝ ∙ b i)ᗮ) b i

theorem gaussian_hit_eq {u v : E} (h : ‖u‖ = ‖v‖) (t : ℝ) :
    stdGaussian E (hit t u) = stdGaussian E (hit t v) := by
  let e : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (u - v))ᗮ.reflection
  have he : e u = v := Submodule.reflection_sub h
  have hp : e ⁻¹' hit t v = hit t u := by
    ext x
    change t * ‖e x‖ ≤ ⟪v, e x⟫ ↔ t * ‖x‖ ≤ ⟪u,x⟫
    rw [← he, e.norm_map, e.inner_map_map]
  exact (congrArg (stdGaussian E) hp).symm.trans
    ((Measure.map_apply e.continuous.measurable (hit_measurable t v)).symm.trans
      (congrArg (fun μ : Measure E => μ (hit t v)) (stdGaussian_map e)))

/-- Gaussian disintegration for every unit generator of any basis. The
reference unit vector `v` can be fixed across all chambers and indices. -/
theorem gaussian_axialLaw (hn : 1 < n) (hu : ‖b i‖ = 1) {v : E} (hv : ‖v‖ = 1) (t : ℝ) :
    AxialLaw (stdGaussian E) b i t ((stdGaussian E).real (hit t v))
      (gaussianCompletion b i) := by
  let K := (ℝ ∙ b i)ᗮ
  have : Nontrivial K := by
    apply (Module.finrank_pos_iff (R := ℝ)).mp
    have he := (ℝ ∙ b i).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton (b.ne_zero i), finrank_eq_card_basis b, Fintype.card_fin] at he
    change 0 < finrank ℝ (ℝ ∙ b i)ᗮ
    omega
  obtain ⟨ν, η, hν, hη, hp⟩ := polar_gaussian K
  have he : gaussianRadius K = η := by
    have he' : (stdGaussian K).map norm = η.map Subtype.val := by
      rw [← hp.map_eq, Measure.map_map measurable_norm hp.measurable]
      have he'' : norm ∘ polar K = (Subtype.val : Radius → ℝ) ∘ Prod.snd := by
        funext p
        have hy : ‖p.1.val‖ = 1 := mem_sphere_zero_iff_norm.mp p.1.property
        simp only [Function.comp_apply, polar, norm_smul, Real.norm_eq_abs, abs_of_pos p.2.property,
          hy, mul_one]
      rw [he'', ← Measure.map_map measurable_subtype_coe measurable_snd,
        Measure.map_snd_prod, measure_univ, one_smul]
    rw [gaussianRadius, he', (MeasurableEmbedding.subtype_coe measurableSet_Ioi).comap_map]
  have hcap : (stdGaussian E).real (hit t v) = (stdGaussian E).real (hit t (b i)) :=
    congrArg ENNReal.toReal (gaussian_hit_eq (hv.trans hu.symm) t)
  rw [hcap, gaussianCompletion, he]
  let Y : Dir K → E := fun d => d.val.val
  refine product_law η b i (ν := ν) hu t Y (by unfold Y; fun_prop)
    (fun d => mem_sphere_zero_iff_norm.mp d.property)
    (fun d => Submodule.mem_orthogonal_singleton_iff_inner_right.mp d.val.property) ?_
  exact (gaussian_split hu).comp ((hp.prod (MeasurePreserving.id (gaussianReal 0 1))).comp
    (MeasurePreserving.symm MeasurableEquiv.prodAssoc
      (measurePreserving_prodAssoc ν η (gaussianReal 0 1))))

end Axial
end SphericalCovering.FrameProbability
