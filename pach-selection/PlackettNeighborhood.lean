module

public import PlackettSupports
public import PlackettLocal

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open Filter Orthant FacetWeights
open scoped Topology
variable {n q : ℕ}

lemma nearby (R : FacetSimplex n) (hr : R.Regular) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ T : FacetSimplex n, dist T.v R.v < δ → T.normalDistance < ε := by
  let D (u : Fin (n+2) → Fin (n+1) → ℝ) :=
    frobenius (fun i j => u i ⬝ᵥ u j - regular n i j)
  have hc : Continuous D := by
    apply frobenius_continuous.comp
    exact continuous_pi fun i => continuous_pi fun j =>
      ((continuous_apply i).dotProduct (continuous_apply j)).sub continuous_const
  have h : ContinuousAt (fun v => D (supports v)) R.v := hc.continuousAt.comp R.supports_continuous
  have hz : D (supports R.v) < ε := by rw [R.supports_eq]; exact (R.normalDistance_zero.mpr hr).trans_lt he
  have ev : ∀ᶠ v in 𝓝 R.v, D (supports v) < ε := h.eventually (gt_mem_nhds hz)
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp ev
  refine ⟨δ,hδ,fun T ht => ?_⟩
  have close : D (supports T.v) < ε := hsub (Metric.mem_ball.mpr ht)
  rw [T.supports_eq] at close
  exact close

/-- Strict local maximality in the original labelled vertex topology, not
    just in the Gram coordinates used to prove the quantitative estimate. -/
theorem vertex_local (hq : 2 ≤ q) (hqn : q ≤ n) (R : FacetSimplex n) (hr : R.Regular) :
    ∃ δ : ℝ, 0 < δ ∧ IsLeast (R.faceAngles q) (benchmark hqn) ∧
      ∀ T : FacetSimplex n, dist T.v R.v < δ →
        ∃ r : ℝ, IsLeast (T.faceAngles q) r ∧ r ≤ benchmark hqn ∧
          (r = benchmark hqn ↔ T.Regular) := by
  obtain ⟨ε,he,best,eq⟩ := local_maximin hq hqn
  obtain ⟨δ,hδ,sub⟩ := nearby R hr he
  have hR := sub R (by rw [dist_self]; exact hδ)
  refine ⟨δ,hδ,(eq R hR).mpr hr,fun T hT => ?_⟩
  have near := sub T hT
  have least := T.minimum_isLeast hqn
  refine ⟨_,least,best.2 ⟨T,near,least⟩,?_,T.minimum_regular hqn⟩
  exact fun h => (eq T near).mp (h ▸ least)

end PachSelection.FacetSimplex
