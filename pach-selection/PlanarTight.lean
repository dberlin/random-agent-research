module

public import PlanarSmooth
public import PlanarRegularThirds

@[expose] public section
noncomputable section
namespace PachSelection.OppositeThirds
open MeasureTheory Real Set Metric

/-- Uniform tightness in a form that also works for nonmeasurable test sets.
A single coupling compactum and its continuous image suffice. -/
lemma uniform_hit (μ : Measure Plane) [IsProbabilityMeasure μ] :
    ∃ R : ℝ, ∀ ε ∈ Icc (0:ℝ) 1, ∀ A : Set Plane, 1/6 ≤ (smooth μ ε).real A →
      ∃ x ∈ A, x ∈ closedBall (0:Plane) R := by
  obtain ⟨K,hK,hμ⟩ := large_compact (μ.prod noise) (by norm_num : (0:ℝ) ≤ 5/6) (by norm_num)
  let f (s : ℝ × Plane × Plane) := perturb s.1 s.2
  have hf : Continuous f := by unfold f perturb; fun_prop
  have hc := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod hK).image hf
  obtain ⟨R,hR⟩ := hc.isBounded.subset_closedBall (0:Plane)
  refine ⟨R,?_⟩
  intro ε hε A hA
  by_contra! hn
  have hs : A ⊆ (closedBall (0:Plane) R)ᶜ := fun x hx => hn x hx
  have hsub : perturb ε ⁻¹' (closedBall (0:Plane) R)ᶜ ⊆ Kᶜ := by
    intro z hz hzk
    exact hz (hR ⟨(ε,z),⟨hε,hzk⟩,rfl⟩)
  have h' := hA.trans (measureReal_mono hs)
  rw [smooth_real μ ε isClosed_closedBall.measurableSet.compl] at h'
  have h'' := h'.trans (measureReal_mono hsub)
  rw [probReal_compl_eq_one_sub hK.measurableSet] at h''
  linarith only [h'',hμ]

lemma uniform_vertex (μ ν : Measure Plane) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∃ R : ℝ, ∀ ε ∈ Icc (0:ℝ) 1, ∀ p a b c, Fan (smooth μ ε) (smooth ν ε) p a b c →
      p ∈ closedBall (0:Plane) R := by
  obtain ⟨r,hr⟩ := uniform_hit μ
  obtain ⟨s,hs⟩ := uniform_hit ν
  refine ⟨max r s,?_⟩
  intro ε hε p a b c h
  obtain ⟨A,B,C,hA,hB,hC,hp⟩ := h.thirds.select (smooth μ ε)
  obtain ⟨x,hx,hx'⟩ := hr ε hε A hA
  obtain ⟨y,hy,hy'⟩ := hs ε hε B hB
  obtain ⟨z,hz,hz'⟩ := hr ε hε C hC
  have hsub : ({x,y,z} : Set Plane) ⊆ closedBall (0:Plane) (max r s) := by
    have hx₁ := closedBall_subset_closedBall (le_max_left r s) hx'
    have hy₁ := closedBall_subset_closedBall (le_max_right r s) hy'
    have hz₁ := closedBall_subset_closedBall (le_max_left r s) hz'
    exact insert_subset hx₁ (insert_subset hy₁ (singleton_subset_iff.mpr hz₁))
  exact convexHull_min hsub (convex_closedBall _ _) (hp x hx y hy z hz)

end PachSelection.OppositeThirds
