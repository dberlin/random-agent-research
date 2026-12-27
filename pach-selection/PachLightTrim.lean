module

public import PachLightEvent
public import PachLightTail

/-! From the pretrim event and conditional concentration to a genuine simultaneous draw. -/

@[expose] public section
namespace PachSelection
open MeasureTheory Matrix WithLp Finset
open scoped Classical
noncomputable section

variable {d : ℕ} {I : Type*} [Fintype I] {D : Matrix (Fin d) (Fin d) ℝ} {i : Fin d}
  {v : I → Fin d → ℝ} {p : I → ℝ} {Q : Set (ShiftSpace i)}
  {A : Set (EuclideanSpace ℝ (Fin d))} {a b c α ε : ℝ}

def lightKept (D : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) (v : I → Fin d → ℝ) (a b c : ℝ)
    (z : LightShifts d) : Finset I :=
  (lightPre D i v a b (z i)).filter fun j => lightTrim c (lightCandidate D i (v j) (z i)) z

def lightFail (D : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) (v : I → Fin d → ℝ) (p : I → ℝ)
    (a b c α : ℝ) : Set (LightShifts d) :=
  {z | ¬ lightBox i a b (lightPad i (z i)) ∨ ¬ lightTrim c (lightPad i (z i)) z ∨
    ∑ j ∈ lightKept D i v a b c z, p j < α/2}

theorem measurableSet_lightFail : MeasurableSet (lightFail D i v p a b c α) := by
  have hc : Continuous (fun z : LightShifts d => lightPad i (z i)) :=
    (lightPad i).continuous_of_finiteDimensional.comp (continuous_apply i)
  refine ((isClosed_lightBox i a b).measurableSet.preimage hc.measurable).compl.union
    ((lightTrim_closed (c := c) hc continuous_id).measurableSet.compl.union
      (measurableSet_lt (f := fun z => ∑ j ∈ lightKept D i v a b c z, p j) ?_
        (measurable_const (a := α/2))))
  simp only [lightKept, lightPre, filter_filter, sum_filter]
  refine Finset.measurable_fun_sum _ fun j _ => Measurable.ite ?_ measurable_const measurable_const
  exact ((measurableSet_lightEligible _ _ _ _ _).preimage (measurable_pi_apply i)).inter
    (lightTrim_closed ((continuous_lightCandidate D i (v j)).comp (continuous_apply i)) continuous_id).measurableSet

/-- Freeze the own shift. Markov is applied to the *weighted fraction* discarded, never
    to a count of atoms or to an unnormalized mass with a potentially tiny threshold. -/
private theorem light_trim_markov (μ : Measure (LightShifts d)) [IsProbabilityMeasure μ]
    (hp : ∀ j, 0 ≤ p j) (hα : 0 < α) (w : ShiftSpace i)
    (hw : lightBox i a b (lightPad i w))
    (he : α ≤ ∑ j ∈ lightPre D i v a b w, p j)
    (htail : ∀ u, lightBox i a b u → μ.real {z | ¬ lightTrim c u z} ≤ ε) :
    μ.real {z | Function.update z i w ∈ lightFail D i v p a b c α} ≤ 3*ε := by
  let T := lightPre D i v a b w
  let M := ∑ j ∈ T, p j
  let B (j : I) : Set (LightShifts d) := {z | ¬ lightTrim c (lightCandidate D i (v j) w) z}
  let F (z : LightShifts d) := ∑ j ∈ T, p j * (B j).indicator (1 : LightShifts d → ℝ) z
  have hm (j : I) : MeasurableSet (B j) := (lightTrim_closed continuous_const continuous_id).measurableSet.compl
  have hi (j : I) (_ : j ∈ T) : Integrable (fun z => p j * (B j).indicator 1 z) μ :=
    ((integrable_const (1:ℝ)).indicator (hm j)).const_mul _
  have hb (j : I) (hj : j ∈ T) : lightBox i a b (lightCandidate D i (v j) w) :=
    (mem_filter.mp hj).2.2.2
  have hI : ∫ z, F z ∂μ ≤ M*ε := by
    unfold F M
    rw [integral_finsetSum T hi, sum_mul]
    refine sum_le_sum fun j hj => ?_
    rw [integral_const_mul, integral_indicator_one (hm j)]
    exact mul_le_mul_of_nonneg_left (htail _ (hb j hj)) (hp j)
  have hF : 0 ≤ᵐ[μ] F := Filter.Eventually.of_forall fun z =>
    sum_nonneg fun j _ => mul_nonneg (hp j) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  have hM : 0 < M := hα.trans_le he
  have htail' : μ.real {z | M/2 ≤ F z} ≤ 2*ε := by
    have h := mul_meas_ge_le_integral_of_nonneg hF (integrable_finsetSum T hi) (M/2)
    apply le_of_mul_le_mul_left _ hM
    linarith only [h,hI]
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    ((add_le_add (htail _ hw) htail').trans_eq (by ring)))
  intro z hz
  simp only [lightFail, Set.mem_ofPred_eq, Function.update_self, hw, not_true_eq_false,
    false_or, lightTrim_update z w hw.1] at hz
  refine hz.imp_right fun h => ?_
  have heq : (∑ j ∈ lightKept D i v a b c (Function.update z i w), p j) + F z = M := by
    simp only [lightKept, Function.update_self, sum_filter, F, M, T, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [lightTrim_update z w (hb j hj).1]
    by_cases h' : lightTrim c (lightCandidate D i (v j) w) z <;> simp [B,h']
  change M/2 ≤ F z
  change α ≤ M at he
  linarith only [he,h,heq]

private theorem light_resample_preserving (μ : ∀ i : Fin d, Measure (ShiftSpace i))
    [∀ i, IsProbabilityMeasure (μ i)] (i : Fin d) :
    MeasurePreserving (fun q : ShiftSpace i × LightShifts d => Function.update q.2 i q.1)
      ((μ i).prod (Measure.pi μ)) (Measure.pi μ) := by
  have hm : Measurable (fun q : ShiftSpace i × LightShifts d => Function.update q.2 i q.1) :=
    measurable_update'.comp measurable_swap
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  let t := Function.update s i Set.univ
  have he : (fun q : ShiftSpace i × LightShifts d => Function.update q.2 i q.1) ⁻¹' Set.univ.pi s =
      s i ×ˢ Set.univ.pi t := by
    ext ⟨w,z⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
    constructor
    · intro h
      refine ⟨by simpa using h i, fun j => ?_⟩
      by_cases hj : j = i
      · subst j; simp [t]
      · simpa [t,Function.update_of_ne hj] using h j
    · rintro ⟨h,g⟩ j
      by_cases hj : j = i
      · subst j; simpa
      · simpa [t,Function.update_of_ne hj] using g j
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), he, Measure.prod_prod, Measure.pi_pi,
    Fintype.prod_eq_mul_prod_subtype_ne (fun j => μ j (t j)) i,
    Fintype.prod_eq_mul_prod_subtype_ne (fun j => μ j (s j)) i]
  simp only [t, Function.update_self, measure_univ, one_mul]
  congr 1
  exact prod_congr rfl fun j _ => by rw [Function.update_of_ne j.property]

/-- Integrating out the other shifts leaves exactly the own-shift light probability. -/
theorem light_failure_le (μ : ∀ i : Fin d, Measure (ShiftSpace i)) [∀ i, IsProbabilityMeasure (μ i)]
    (hp : ∀ j, 0 ≤ p j) (hα : 0 < α) (hε : 0 ≤ ε)
    (hQ : MeasurableSet Q) (hA : MeasurableSet A)
    (hsupp : ∀ᵐ w ∂μ i, w ∈ Q ∧ lightDir D i w ∈ A ∧ lightBox i a b (lightPad i w))
    (htail : ∀ u, lightBox i a b u → (Measure.pi μ).real {z | ¬ lightTrim c u z} ≤ ε) :
    (Measure.pi μ).real (lightFail D i v p a b c α) ≤
      (μ i).real (lightEvent D i v p Q A a b α) + 3*ε := by
  let B := lightFail D i v p a b c α
  let L := lightEvent D i v p Q A a b α
  let T := fun q : ShiftSpace i × LightShifts d => Function.update q.2 i q.1
  let ν := Measure.pi μ
  have hm : MeasurableSet B := measurableSet_lightFail
  have hl : MeasurableSet L := measurableSet_lightEvent hQ hA
  have hT : MeasurePreserving T ((μ i).prod ν) ν := light_resample_preserving μ i
  have hi : Integrable ((T ⁻¹' B).indicator (1 : ShiftSpace i × LightShifts d → ℝ)) ((μ i).prod ν) :=
    (integrable_const _).indicator (hm.preimage hT.measurable)
  change ν.real B ≤ (μ i).real L + 3*ε
  rw [← hT.measureReal_preimage hm.nullMeasurableSet, ← integral_indicator_one (hm.preimage hT.measurable),
    integral_prod _ hi]
  have hR : Integrable (fun w => L.indicator (1 : ShiftSpace i → ℝ) w + 3*ε) (μ i) :=
    ((integrable_const _).indicator hl).add (integrable_const _)
  refine le_trans (integral_mono_ae hi.integral_prod_left hR ?_) ?_
  · filter_upwards [hsupp] with w hw
    let E := {z : LightShifts d | Function.update z i w ∈ B}
    have he : MeasurableSet E := hm.preimage measurable_update_left
    change (∫ z, E.indicator (1 : LightShifts d → ℝ) z ∂ν) ≤ _
    rw [integral_indicator_one he]
    by_cases h : w ∈ L
    · rw [Set.indicator_of_mem h]; exact measureReal_le_one.trans (le_add_of_nonneg_right (by positivity))
    · rw [Set.indicator_of_notMem h, zero_add]
      exact light_trim_markov ν hp hα w hw.2.2
        (le_of_not_gt (fun h' => h ⟨hw.1,hw.2.1,h'⟩)) htail
  · have hI : Integrable (L.indicator (1 : ShiftSpace i → ℝ)) (μ i) :=
      (integrable_const _).indicator hl
    rw [integral_add hI (integrable_const _), integral_indicator_one hl]
    simp

end
end PachSelection
