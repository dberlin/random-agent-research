module

public import PachClusterGap

@[expose] public section
noncomputable section
namespace PachSelection.Spherical
open MeasureTheory ProbabilityTheory Set Real

/-- Strict half-line conditional probability for a standard Gaussian. -/
def success (t : ℝ) := standard.real (Ioi (-t))

lemma success_mono : Monotone success := by
  intro x y h
  exact measureReal_mono (Ioi_subset_Ioi (neg_le_neg h))

lemma success_pos (t : ℝ) : 0 < success t := by
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  intro he
  have h := gaussianReal_absolutelyContinuous' 0 one_ne_zero he
  exact (isOpen_Ioi.measure_pos volume (nonempty_Ioi (a := -t))).ne' h

lemma success_symm (t : ℝ) : success (-t) = 1-success t := by
  let : NullSingletonClass standard := nullSingletonClass_gaussianReal one_ne_zero
  have hg : standard.map (fun x : ℝ => -x) = standard := by simp [standard,gaussianReal_map_neg]
  have hs : standard (Ioi t) = standard (Iio (-t)) := by
    calc
      standard (Ioi t) = (standard.map (fun x : ℝ => -x)) (Ioi t) := by rw [hg]
      _ = _ := by
        rw [Measure.map_apply (by fun_prop) measurableSet_Ioi]
        congr 1
        ext x
        change t < -x ↔ x < -t
        constructor <;> intro h <;> linarith only [h]
  unfold success
  rw [neg_neg,← probReal_compl_eq_one_sub measurableSet_Ioi,compl_Ioi,Measure.real,hs,
    measure_congr Iio_ae_eq_Iic]
  rfl

lemma success_zero : success 0 = 1/2 := by
  have h := success_symm 0
  rw [neg_zero] at h
  linarith only [h]

def factor (a : ℝ) : SymmetricFactor where
  T x := success (a*x)
  meas := success_mono.measurable.comp (measurable_const.mul measurable_id)
  pos _ := success_pos _
  lt x := by
    have h := success_pos (-(a*x))
    rwa [success_symm,sub_pos] at h
  symm x := by rw [mul_neg,success_symm]

lemma conditional_success (a b z : ℝ) (hb : 0 < b) :
    (∫ t, if 0 < a*z + b*t then (1:ℝ) else 0 ∂standard) = (factor (a/b)).T z := by
  change _ = standard.real (Ioi (-(a/b*z)))
  rw [← integral_indicator_one measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with t
  have he : 0 < a*z+b*t ↔ t ∈ Ioi (-(a/b*z)) := by
    rw [mem_Ioi,div_mul_eq_mul_div,← neg_div,div_lt_iff₀ hb]
    constructor <;> intro h <;> linarith only [h]
  simp only [indicator,Pi.one_apply,he]

end PachSelection.Spherical
