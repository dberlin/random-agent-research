module

public import FaceBrunnLine

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.PlanarBM
open MeasureTheory Set Real
open scoped ENNReal

abbrev Region := Set (ℝ × ℝ)

def fiber (A : Region) (x : ℝ) := Prod.mk x ⁻¹' A

def length (A : Region) (x : ℝ) := volume.real (fiber A x)

def peak (A : Region) := sSup (range (length A))

variable {A : Region}

lemma fiber_compact (hA : IsCompact A) (x : ℝ) : IsCompact (fiber A x) := by
  have he : fiber A x = Prod.snd '' (A ∩ {p | p.1 = x}) := by
    ext y
    constructor
    · exact fun h => ⟨(x,y),⟨h,rfl⟩,rfl⟩
    rintro ⟨⟨w,z⟩,⟨h,hw⟩,rfl⟩
    change w = x at hw
    subst w; exact h
  rw [he]
  exact (hA.inter_right (isClosed_eq continuous_fst continuous_const)).image continuous_snd

lemma length_meas (hA : IsCompact A) : Measurable (length A) :=
  (measurable_measure_prodMk_left (ν := (volume : Measure ℝ)) hA.measurableSet).ennreal_toReal

lemma length_integral (hA : IsCompact A) : Integrable (length A) volume ∧
    (∫ x, length A x) = volume.real A := by
  let f := A.indicator (1 : ℝ × ℝ → ℝ)
  have hi : Integrable f (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (integrable_indicator_iff hA.measurableSet).mpr (integrableOn_const hA.measure_lt_top.ne)
  have he (x) : (∫ y, f (x,y)) = length A x := by
    rw [length,← integral_indicator_one (fiber_compact hA x).measurableSet]
    rfl
  have h := hi.integral_prod_left
  simp_rw [he] at h
  refine ⟨h,?_⟩
  rw [← integral_indicator_one hA.measurableSet,Measure.volume_eq_prod,integral_prod _ hi]
  exact integral_congr_ae (.of_forall fun x => (he x).symm)

lemma length_le (hA : IsCompact A) (x : ℝ) : length A x ≤ peak A := by
  have hb : BddAbove (range (length A)) := by
    refine ⟨volume.real (Prod.snd '' A),?_⟩
    rintro _ ⟨y,rfl⟩
    exact measureReal_mono (s₁ := fiber A y) (fun z hz => ⟨(y,z),hz,rfl⟩)
      (hA.image continuous_snd).measure_lt_top.ne
  exact le_csSup hb (mem_range_self x)

lemma peak_pos (hA : IsCompact A) (hp : 0 < volume.real A) : 0 < peak A := by
  by_contra! hu
  have h : (∫ x, length A x) ≤ 0 := integral_nonpos (fun x => (length_le hA x).trans hu)
  rw [(length_integral hA).2] at h
  exact hp.not_ge h

lemma fiber_nonempty {x : ℝ} (h : 0 < length A x) : (fiber A x).Nonempty := by
  by_contra he
  rw [length,not_nonempty_iff_eq_empty.mp he] at h
  simp at h

end PachSelection.Orthant.PlanarBM
