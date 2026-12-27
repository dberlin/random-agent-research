module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

namespace ThresholdCounting
open MeasureTheory Finset
noncomputable section

namespace Independent
variable {I : Type} [Fintype I] [DecidableEq I]

def replace (i : I) (z : (I → ℝ) × ℝ) := Function.update z.1 i z.2

omit [Fintype I] in
lemma replace_measurable (i : I) : Measurable (replace i) := by
  apply Measurable.of_eval
  intro j
  by_cases h : j = i
  · subst j; simpa [replace] using (measurable_snd : Measurable (Prod.snd : (I → ℝ) × ℝ → ℝ))
  · simp only [replace,Function.update_of_ne h]
    exact (measurable_pi_apply j).comp measurable_fst

/-- The old value of the chosen coordinate is ignored, so the same outside
integral can be used for either of its laws, even in the presence of atoms. -/
lemma replace_preserving (μ : I → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (i : I) :
    MeasurePreserving (replace i) ((Measure.pi μ).prod ν)
      (Measure.pi (Function.update μ i ν)) := by
  have : ∀ j, IsProbabilityMeasure (Function.update μ i ν j) := by
    intro j; by_cases h : j = i
    · subst j; rw [Function.update_self]; infer_instance
    · rw [Function.update_of_ne h]; infer_instance
  refine ⟨replace_measurable i,Eq.symm (Measure.pi_eq ?_)⟩
  intro s hs
  let t : I → Set ℝ := Function.update s i Set.univ
  have rect : replace i ⁻¹' (Set.univ.pi s) = (Set.univ.pi t) ×ˢ s i := by
    ext z
    simp only [Set.mem_preimage,Set.mem_pi,Set.mem_univ,forall_true_left,Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_, by simpa [replace] using h i⟩
      by_cases a : j = i
      · subst j; simp [t]
      · simpa [t,replace,a] using h j
    · rintro ⟨h,e⟩ j
      by_cases a : j = i
      · subst j; simpa [replace] using e
      · simpa [t,replace,a] using h j
  rw [Measure.map_apply (replace_measurable i) (MeasurableSet.univ_pi hs),rect,
    Measure.prod_prod,Measure.pi_pi]
  rw [← prod_erase_mul _ _ (mem_univ i),← prod_erase_mul _
    (fun j => Function.update μ i ν j (s j)) (mem_univ i)]
  simp only [t,Function.update_self,measure_univ,mul_one]
  congr 1
  exact prod_congr rfl fun j hj => by simp [Function.update_of_ne (mem_erase.mp hj).1]

lemma replace_integral (μ : I → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (i : I)
    (f : (I → ℝ) → ℝ) (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) :
    (∫ x, f x ∂Measure.pi (Function.update μ i ν)) =
      ∫ x, (∫ t, f (Function.update x i t) ∂ν) ∂Measure.pi μ := by
  have hp := replace_preserving μ ν i
  have h : Integrable (f ∘ replace i) ((Measure.pi μ).prod ν) :=
    (integrable_const (1 : ℝ)).mono' (hf.comp hp.measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => hb _)
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable]
  exact integral_prod _ h

lemma switch (μ : I → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (i : I)
    (f : (I → ℝ) → ℝ) (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) {e : ℝ}
    (he : ∀ x, |(∫ t, f (Function.update x i t) ∂μ i) -
        ∫ t, f (Function.update x i t) ∂ν| ≤ e) :
    |(∫ x, f x ∂Measure.pi μ) - ∫ x, f x ∂Measure.pi (Function.update μ i ν)| ≤ e := by
  have left := replace_integral μ (μ i) i f hf hb
  rw [Function.update_eq_self] at left
  rw [left,replace_integral μ ν i f hf hb]
  have h (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
      Integrable (fun x => ∫ t, f (Function.update x i t) ∂ρ) (Measure.pi μ) := by
    have a : Integrable (f ∘ replace i) ((Measure.pi μ).prod ρ) :=
      (integrable_const (1 : ℝ)).mono' (hf.comp (replace_measurable i)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun _ => hb _)
    exact a.integral_prod_left
  rw [← integral_sub (h _) (h _),← Real.norm_eq_abs]
  simpa using (norm_integral_le_of_norm_le_const
    (μ := Measure.pi μ) (f := fun x => (∫ t, f (Function.update x i t) ∂μ i) -
      ∫ t, f (Function.update x i t) ∂ν) (Filter.Eventually.of_forall fun x =>
        (Real.norm_eq_abs _).trans_le (he x)))

theorem telescope (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : (I → ℝ) → ℝ) (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) {e : ℝ}
    (he : ∀ i x, |(∫ t, f (Function.update x i t) ∂μ) -
        ∫ t, f (Function.update x i t) ∂ν| ≤ e) :
    |(∫ x, f x ∂Measure.pi (fun _ => μ)) - ∫ x, f x ∂Measure.pi (fun _ => ν)| ≤
      Fintype.card I * e := by
  let law (S : Finset I) (i : I) := if i ∈ S then ν else μ
  let mean (S : Finset I) := ∫ x, f x ∂Measure.pi (law S)
  have go (S : Finset I) : |mean ∅ - mean S| ≤ S.card * e := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      have : ∀ j, IsProbabilityMeasure (law S j) := by intro j; unfold law; split <;> infer_instance
      have a : law (insert i S) = Function.update (law S) i ν := by
        funext j; by_cases h : j = i
        · subst j; simp [law]
        · simp [law,h]
      have one : |mean S - mean (insert i S)| ≤ e := by
        unfold mean
        rw [a]
        exact switch (law S) ν i f hf hb (fun x => by simpa [law,hi] using he i x)
      refine (abs_sub_le _ (mean S) _).trans ((add_le_add ih one).trans_eq ?_)
      rw [card_insert_of_notMem hi,Nat.cast_succ,add_mul,one_mul]
  simpa [mean,law] using go univ

end Independent
end
end ThresholdCounting
