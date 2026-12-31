module

public import CentroidAverage

@[expose] public section
noncomputable section
namespace PachSelection.Centroid
open MeasureTheory Filter Set
variable {E : Type} [MeasurableSpace E] [TopologicalSpace E] [BorelSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ] [Measure.InnerRegular μ] {f : E → ℝ}

lemma positive_ae (μ : Measure E) [IsProbabilityMeasure μ] [Measure.InnerRegular μ]
    (hf : Continuous f) : ∀ᵐ x ∂μ, 0 < tail μ f (f x) := by
  let S := {x | ¬0 < tail μ f (f x)}
  rw [ae_iff]
  change μ S = 0
  rw [← measureReal_eq_zero_iff (measure_ne_top μ S)]
  by_contra! h
  have p := lt_of_le_of_ne measureReal_nonneg h.symm
  have sub : S ⊆ {x | tail μ f (f x) < μ.real S/2} :=
    fun _ hx => (le_of_not_gt hx).trans_lt (half_pos p)
  exact (half_lt_self p).not_ge ((measureReal_mono sub).trans (rank_bound hf (half_pos p).le))

/-- A scalar form of the depth inequality. The domain of concavity
    excludes zero-volume cuts, which need no differentiability at all. -/
lemma depth (hf : Continuous f) (hi : Integrable f μ)
    (conc : ConcaveOn ℝ {t | 0 < tail μ f t} (root μ f)) :
    (4/5)^4 ≤ tail μ f (∫ x, f x ∂μ) := by
  let m := ∫ x, f x ∂μ
  suffices h : (∫ x, root μ f (f x) ∂μ) ≤ root μ f m by
    rw [← fourth]
    exact pow_le_pow_left₀ (by norm_num) ((average hf).trans h) 4
  have pos := positive_ae μ hf
  by_cases gap : ∃ r, m < r ∧ 0 < tail μ f r
  · obtain ⟨r,hr,hp⟩ := gap
    have left : 0 < tail μ f (m-1) := hp.trans_le (tail_anti μ f (by linarith))
    obtain ⟨c,hc⟩ := support conc (m:=m) (l:=m-1) (r:=r) left hp (by linarith) hr
    have lin : Integrable (fun x => c*(f x-m)) μ := (hi.sub (integrable_const m)).const_mul _
    refine (integral_mono_ae (root_integrable μ hf) ((integrable_const _).add lin)
      (pos.mono fun x hx => hc (f x) hx)).trans_eq ?_
    change (∫ x, root μ f m + c*(f x-m) ∂μ) = root μ f m
    rw [integral_add (integrable_const _) lin,integral_const_mul,integral_sub hi (integrable_const _)]
    simp [m]
  · have le : f ≤ᵐ[μ] (fun _ => m) := pos.mono fun x hx => le_of_not_gt fun h => gap ⟨f x,h,hx⟩
    have eq := (integral_eq_iff_of_ae_le hi (integrable_const _) le).mp (by simp [m])
    exact (integral_congr_ae (eq.fun_comp (root μ f))).trans_le (by simp)

end PachSelection.Centroid
