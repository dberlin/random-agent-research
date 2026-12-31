module

public import CentroidSections
public import Mathlib.Analysis.LocallyConvex.Separation

@[expose] public section
noncomputable section
namespace PachSelection.Centroid
open MeasureTheory ProbabilityTheory Module Set Filter
open scoped ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K : Set E}

omit [BorelSpace E] in
/-- No closure is needed in the centroid conclusion: a separating
    functional would have to equal its strict upper bound almost surely. -/
lemma interior_mean {μ : Measure E} [IsProbabilityMeasure μ] (op : IsOpen K) (cv : Convex ℝ K)
    (inside : ∀ᵐ x ∂μ, x ∈ K) (hi : Integrable (fun x => x) μ) : (∫ x, x ∂μ) ∈ K := by
  by_contra outside
  obtain ⟨f,hf⟩ := geometric_hahn_banach_open_point cv op outside
  have le : (fun x => f x) ≤ᵐ[μ] (fun _ => f (∫ x, x ∂μ)) := inside.mono fun x hx => (hf x hx).le
  have eq := (integral_eq_iff_of_ae_le (f.integrable_comp hi) (integrable_const _) le).mp
    (by rw [f.integral_comp_comm hi,integral_const,probReal_univ,one_smul])
  obtain ⟨x,hx,e⟩ := (inside.and eq).exists
  exact (hf x hx).ne e

/-- Four-dimensional Grünbaum inequality in inner-product coordinates.
    One center works for all directions, including the zero functional. -/
theorem four (hd : finrank ℝ E = 4) (ne : K.Nonempty) (op : IsOpen K)
    (bounded : Bornology.IsBounded K) (cv : Convex ℝ K) :
    ∃ z ∈ K, ∀ (f : E →L[ℝ] ℝ) (a : ℝ), a ≤ f z →
      (4/5)^4 * volume.real K ≤ volume.real (K ∩ {x | a ≤ f x}) := by
  have nz : volume K ≠ 0 := (op.measure_pos volume ne).ne'
  have top : volume K ≠ ∞ := bounded.measure_lt_top.ne
  have pos : 0 < volume.real K := ENNReal.toReal_pos nz top
  let μ := ProbabilityTheory.cond volume K
  let _ : IsProbabilityMeasure μ := cond_isProbabilityMeasure_of_finite nz top
  have mem : ∀ᵐ x ∂μ, x ∈ K := ae_cond_mem op.measurableSet
  have int : Integrable (fun x => x) μ := by
    have h : IntegrableOn (fun x : E => x) (closure K) volume :=
      continuous_id.continuousOn.integrableOn_compact bounded.isCompact_closure
    exact (h.mono_set subset_closure).smul_measure (ENNReal.inv_ne_top.mpr nz)
  refine ⟨_,interior_mean op cv mem int,?_⟩
  intro f a ha
  have h : (4/5)^4 ≤ tail μ f (∫ x, f x ∂μ) :=
    depth f.continuous (f.integrable_comp int) (cut_concave hd pos bounded cv (cut_volume op cv pos f))
  rw [f.integral_comp_comm int] at h
  have e := h.trans (tail_anti μ f ha)
  unfold tail μ at e
  simp only [measureReal_def,cond_apply op.measurableSet,ENNReal.toReal_mul,ENNReal.toReal_inv] at e
  rw [mul_comm]
  exact (le_inv_mul_iff₀ pos).mp e

end PachSelection.Centroid
