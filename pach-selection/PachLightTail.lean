module

public import PachLightBasic

/-! Conditional concentration for shifted cells. Only the means, support, and independence
    of the different rows are needed; no symmetry of the chosen laws is used. -/

@[expose] public section
namespace PachSelection
open MeasureTheory ProbabilityTheory Matrix Finset Real
open scoped NNReal
noncomputable section

variable {d : ℕ} {a b c t ε : ℝ}

abbrev LightShifts (d : ℕ) := ∀ i : Fin d, ShiftSpace i

def lightShift (z : LightShifts d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i => -lightPad i (z i)

def lightTrim (c : ℝ) (u : Fin d → ℝ) (z : LightShifts d) : Prop :=
  ∀ j, |(u ᵥ* lightShift z) j| ≤ c

theorem lightTrim_update (z : LightShifts d) {i : Fin d} (w : ShiftSpace i)
    {u : Fin d → ℝ} (hu : u i = 0) :
    lightTrim c u (Function.update z i w) ↔ lightTrim c u z := by
  have he : u ᵥ* lightShift (Function.update z i w) = u ᵥ* lightShift z := by
    rw [vecMul_eq_sum, vecMul_eq_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : j = i
    · subst j; simp [hu]
    · change u j • -lightPad j (Function.update z i w j) = u j • -lightPad j (z j)
      rw [Function.update_of_ne h]
  simp only [lightTrim, he]

theorem lightTrim_closed {X : Type*} [TopologicalSpace X] {u : X → Fin d → ℝ}
    {z : X → LightShifts d} (hu : Continuous u) (hz : Continuous z) :
    IsClosed {x | lightTrim c (u x) (z x)} := by
  simp only [lightTrim, Set.ofPred_forall]
  apply isClosed_iInter
  intro j
  apply isClosed_le _ continuous_const
  change Continuous (fun x => |∑ i, u x i * -lightPad i (z x i) j|)
  refine Continuous.abs (continuous_finsetSum univ fun i _ => ?_)
  have hc := (lightPad i).continuous_of_finiteDimensional
  change Continuous (fun x => u x i * -lightPad i (z x i) j)
  fun_prop

private theorem light_hoeffding {Ω : Fin d → Type} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (X : ∀ i, Ω i → ℝ) (hm : ∀ i, Measurable (X i))
    (hc : 0 ≤ c) (hμ : (d:ℝ) * a * t ≤ c / 2)
    (hX : ∀ i, ∀ᵐ z ∂μ i, |X i z| ≤ a^2)
    (hmean : ∀ i, |∫ z, X i z ∂μ i| ≤ a * t) :
    (Measure.pi μ).real {z | c < ∑ i, X i (z i)} ≤
      exp (-(c/2)^2 / (2 * (d * (a^2)^2))) := by
  let m (i : Fin d) := ∫ z, X i z ∂μ i
  let Y (i : Fin d) (z : Ω i) := X i z - m i
  let r := (‖a^2 - -(a^2)‖₊ / 2)^2
  have hi := iIndepFun_pi (μ := μ) (X := Y) (fun i => ((hm i).sub_const _).aemeasurable)
  have hg (i : Fin d) (_ : i ∈ univ) : HasSubgaussianMGF (fun z => Y i (z i)) r (Measure.pi μ) := by
    have h := hasSubgaussianMGF_of_mem_Icc (a := -(a^2)) (b := a^2)
      ((hm i).comp (measurePreserving_eval μ i).measurable).aemeasurable
      ((measurePreserving_eval μ i).quasiMeasurePreserving.ae
        ((hX i).mono fun z hz => abs_le.mp hz))
    change HasSubgaussianMGF (fun z : ∀ j, Ω j => X i (z i) - ∫ w, X i (w i) ∂Measure.pi μ)
      r (Measure.pi μ) at h
    rw [integral_comp_eval (hm i).aestronglyMeasurable] at h
    exact h
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hi (c := fun _ => r) hg
    (show 0 ≤ c/2 by positivity)
  have hr : (r : ℝ) = (a^2)^2 := by
    simp only [r, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_two, coe_nnNorm, Real.norm_eq_abs,
      sub_neg_eq_add, abs_of_nonneg (by positivity : 0 ≤ a^2+a^2)]
    ring
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, hr] at h
  refine le_trans (measureReal_mono ?_) h
  intro z hz
  have hs := sum_le_sum (s := univ) (fun i _ => (le_abs_self _).trans (hmean i))
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  change c < ∑ i, X i (z i) at hz
  change c / 2 ≤ ∑ i, (X i (z i) - m i)
  rw [sum_sub_distrib]
  unfold m
  linarith only [hμ, hz, hs]

/-- A fixed vector has small trimming failure probability under the actual product law. -/
theorem lightTrim_tail (μ : ∀ i : Fin d, Measure (ShiftSpace i)) [∀ i, IsProbabilityMeasure (μ i)]
    (hbox : ∀ i, ∀ᵐ z ∂μ i, lightBox i a b (lightPad i z))
    (hint : ∀ i, Integrable (fun z => z) (μ i)) (hmean : ∀ i, ‖∫ z, z ∂μ i‖ ≤ t)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hμ : (d:ℝ) * a * t ≤ c / 2)
    (hε : 2*d*exp (-(c/2)^2 / (2 * (d * (a^2)^2))) ≤ ε)
    {u : Fin d → ℝ} (hu : ∀ j, |u j| ≤ a) :
    (Measure.pi μ).real {z | ¬ lightTrim c u z} ≤ ε := by
  let E := exp (-(c/2)^2 / (2 * (d * (a^2)^2)))
  have htail (v : Fin d → ℝ) (hv : ∀ j, |v j| ≤ a) (j : Fin d) :
      (Measure.pi μ).real {z | c < (v ᵥ* lightShift z) j} ≤ E := by
    let X (i : Fin d) (z : ShiftSpace i) := v i * -lightPad i z j
    refine light_hoeffding μ X (fun i => ?_) hc hμ (fun i => ?_) (fun i => ?_)
    · have := (lightPad i).continuous_of_finiteDimensional
      unfold X; fun_prop
    · filter_upwards [hbox i] with z hz
      rw [show X i z = _ from rfl, abs_mul, abs_neg, sq]
      exact mul_le_mul (hv i) (hz.2.1 j).1 (abs_nonneg _) ha
    · have ht : 0 ≤ t := (norm_nonneg _).trans (hmean i)
      have he : |lightPad i (∫ z, z ∂μ i) j| ≤ t := by
        by_cases hj : j = i
        · subst j; simpa
        · rw [← Real.norm_eq_abs]
          rw [show lightPad i (∫ z, z ∂μ i) j = _ from lightPad_other i _ ⟨j,hj⟩]
          exact (PiLp.norm_apply_le (∫ z, z ∂μ i) ⟨j,hj⟩).trans (hmean i)
      let L := ((ContinuousLinearMap.proj j).comp (lightPad i).toContinuousLinearMap)
      change |∫ z, v i * -L z ∂μ i| ≤ _
      rw [integral_const_mul, integral_neg, L.integral_comp_comm (hint i), abs_mul, abs_neg]
      exact mul_le_mul (hv i) he (abs_nonneg _) ha
  have hcoord (j : Fin d) : (Measure.pi μ).real {z | c < |(u ᵥ* lightShift z) j|} ≤ E + E := by
    refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
      (add_le_add (htail u hu j) (htail (-u) (fun k => by simpa using hu k) j)))
    intro z hz
    simp only [Set.mem_ofPred_eq, lt_abs, Set.mem_union, neg_vecMul, Pi.neg_apply] at *
    exact hz
  refine le_trans (measureReal_mono ?_) ((measureReal_iUnion_fintype_le _).trans
    ((sum_le_sum (fun j _ => hcoord j)).trans ?_))
  · intro z hz
    simpa only [Set.mem_ofPred_eq, lightTrim, not_forall, not_le, Set.mem_iUnion] using hz
  · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold E; linarith only [hε]

end
end PachSelection
