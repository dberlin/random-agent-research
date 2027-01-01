module

public import PlanarLaw

@[expose] public section
noncomputable section
namespace PachSelection.OppositeThirds
open MeasureTheory ProbabilityTheory Real Set Filter

lemma prod_pos {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {U : Set (X × Y)} (h : ∀ x, ν (Prod.mk x ⁻¹' U) ≠ 0) : (μ.prod ν) U ≠ 0 := by
  intro h₀
  have he : ∀ᵐ z ∂μ.prod ν, z ∉ U := ae_iff.mpr (by simpa using h₀)
  obtain ⟨x,hx⟩ := (Measure.ae_ae_of_ae_prod he).exists
  apply h x
  change ν {a | (x,a) ∈ U} = 0
  simpa only [ae_iff,not_not] using hx

abbrev scalarNoise := gaussianReal 0 1

def pairPoint (z : ℝ × ℝ) : Plane := ![z.1,z.2]

lemma pairPoint_continuous : Continuous pairPoint := by
  apply continuous_pi
  intro i; fin_cases i <;> simp [pairPoint] <;> fun_prop

def noise := (scalarNoise.prod scalarNoise).map pairPoint

instance : IsProbabilityMeasure noise :=
  (Measure.isProbabilityMeasure_map_iff pairPoint_continuous.measurable.aemeasurable).mpr inferInstance

lemma pairNoise_positive {U : Set (ℝ × ℝ)} (ho : IsOpen U) (hne : U.Nonempty) :
    (scalarNoise.prod scalarNoise) U ≠ 0 := by
  obtain ⟨⟨a,b⟩,hx⟩ := hne
  obtain ⟨V,W,hV,hW,ha,hb,hs⟩ := isOpen_prod_iff.mp ho a b hx
  apply ne_of_gt
  refine lt_of_lt_of_le ?_ (measure_mono hs)
  rw [Measure.prod_prod]
  have hp {S : Set ℝ} (h : IsOpen S) (h' : S.Nonempty) : 0 < scalarNoise S := by
    apply pos_iff_ne_zero.mpr
    intro he
    exact (h.measure_pos volume h').ne' (gaussianReal_absolutelyContinuous' 0 one_ne_zero he)
  exact ENNReal.mul_pos (hp hV ⟨a,ha⟩).ne' (hp hW ⟨b,hb⟩).ne'

lemma noise_regular : RegularLaw noise := by
  constructor
  · intro θ h
    have hmeas : MeasurableSet {x | height θ x = h} :=
      (isClosed_eq (height_continuous continuous_const continuous_id) continuous_const).measurableSet
    rw [measureReal_def,noise,Measure.map_apply pairPoint_continuous.measurable hmeas]
    suffices he : scalarNoise.prod scalarNoise (pairPoint ⁻¹' {x | height θ x = h}) = 0 by
      rw [he,ENNReal.toReal_zero]
    let : NullSingletonClass scalarNoise := nullSingletonClass_gaussianReal one_ne_zero
    by_cases hc : cos θ = 0
    · have hs : sin θ ≠ 0 := by
        intro hz; have hh := Real.sin_sq_add_cos_sq θ; rw [hc,hz] at hh; norm_num at hh
      have hsub : pairPoint ⁻¹' {x | height θ x = h} ⊆ ({h/sin θ} : Set ℝ) ×ˢ (univ : Set ℝ) := by
        rintro ⟨x,y⟩ he
        simp only [mem_preimage,mem_ofPred_eq,height,pairPoint,Matrix.cons_val_zero,
          hc,zero_mul,add_zero] at he
        exact ⟨(eq_div_iff hs).mpr ((mul_comm _ _).trans he),mem_univ _⟩
      exact measure_mono_null hsub (by rw [Measure.prod_prod,measure_singleton,zero_mul])
    · apply Measure.measure_prod_null_of_ae_null (pairPoint_continuous.measurable hmeas)
      refine Eventually.of_forall fun x => ?_
      refine measure_mono_null (t := {(h-sin θ*x)/cos θ}) ?_ (measure_singleton _)
      intro y hy
      change height θ (pairPoint (x,y)) = h at hy
      simp [height,pairPoint] at hy
      exact (eq_div_iff hc).mpr (by linarith only [hy])
  · intro U ho hn
    apply ENNReal.toReal_pos _ (measure_ne_top _ _)
    rw [noise,Measure.map_apply pairPoint_continuous.measurable ho.measurableSet]
    apply pairNoise_positive (ho.preimage pairPoint_continuous)
    obtain ⟨x,hx⟩ := hn
    have h : pairPoint (x 0,x 1) = x := by ext i; fin_cases i <;> simp [pairPoint]
    exact ⟨(x 0,x 1),show pairPoint _ ∈ U from h.symm ▸ hx⟩

def perturb (ε : ℝ) (z : Plane × Plane) := z.1+ε • z.2

lemma perturb_continuous (ε : ℝ) : Continuous (perturb ε) := by unfold perturb; fun_prop

def smooth (μ : Measure Plane) (ε : ℝ) := (μ.prod noise).map (perturb ε)

variable (μ : Measure Plane) [IsProbabilityMeasure μ]

instance (ε : ℝ) : IsProbabilityMeasure (smooth μ ε) :=
  (Measure.isProbabilityMeasure_map_iff (perturb_continuous ε).measurable.aemeasurable).mpr inferInstance

omit [IsProbabilityMeasure μ] in
lemma smooth_real (ε : ℝ) {U : Set Plane} (hU : MeasurableSet U) :
    (smooth μ ε).real U = (μ.prod noise).real (perturb ε ⁻¹' U) := by
  rw [smooth,measureReal_def,Measure.map_apply (perturb_continuous _).measurable hU]; rfl

theorem smooth_regular {ε : ℝ} (he : ε ≠ 0) : RegularLaw (smooth μ ε) := by
  constructor
  · intro θ h
    have hm : MeasurableSet {x | height θ x = h} :=
      (isClosed_eq (height_continuous continuous_const continuous_id) continuous_const).measurableSet
    rw [smooth_real μ ε hm,measureReal_def]
    suffices hz : μ.prod noise (perturb ε ⁻¹' {x | height θ x = h}) = 0 by rw [hz,ENNReal.toReal_zero]
    apply Measure.measure_prod_null_of_ae_null ((perturb_continuous ε).measurable hm)
    refine Eventually.of_forall fun x => ?_
    have hl := noise_regular.line θ ((h-height θ x)/ε)
    have hn : noise {y | height θ y = (h-height θ x)/ε} = 0 := by
      by_contra hne
      exact (ENNReal.toReal_pos hne (measure_ne_top _ _)).ne' hl
    refine measure_mono_null ?_ hn
    intro y hy
    change height θ (x+ε • y) = h at hy
    rw [height_add,height_smul] at hy
    exact (eq_div_iff he).mpr (by linarith only [hy])
  · intro U ho hn
    rw [smooth_real μ ε ho.measurableSet]
    apply ENNReal.toReal_pos _ (measure_ne_top _ _)
    apply prod_pos
    intro x
    have ht : IsOpen (Prod.mk x ⁻¹' (perturb ε ⁻¹' U)) :=
      (ho.preimage (perturb_continuous ε)).preimage (by fun_prop)
    obtain ⟨y,hy⟩ := hn
    have hn' : (Prod.mk x ⁻¹' (perturb ε ⁻¹' U)).Nonempty := by
      refine ⟨ε⁻¹ • (y-x),?_⟩
      change x+ε • ε⁻¹ • (y-x) ∈ U
      rwa [smul_inv_smul₀ he,add_sub_cancel]
    intro hz
    have hp := noise_regular.positive _ ht hn'
    rw [measureReal_def,hz,ENNReal.toReal_zero] at hp
    exact lt_irrefl _ hp

omit [IsProbabilityMeasure μ] in
lemma smooth_zero : smooth μ 0 = μ := by
  ext U hu
  rw [smooth,Measure.map_apply (perturb_continuous _).measurable hu]
  have he : perturb 0 ⁻¹' U = U ×ˢ (univ : Set Plane) := by ext z; simp [perturb]
  rw [he,Measure.prod_prod,measure_univ,mul_one]

end PachSelection.OppositeThirds
