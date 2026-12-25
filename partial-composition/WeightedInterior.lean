module
public import WeightedRadical
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Uniqueness

@[expose] public section
namespace PartialComposition.Weighted
noncomputable section

private theorem analytic_ray {I : Type} {w : I → ℕ} {D : ℕ} {p : (I → ℝ) → ℝ}
    (hp : Budget w (fun i z => z i) D p) (x : I → ℝ) :
    AnalyticOnNhd ℝ (fun t : ℝ => p (fun i => t * x i)) Set.univ := by
  intro t _
  induction hp with
  | const => exact analyticAt_const
  | var i => exact analyticAt_id.mul analyticAt_const
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh
  | mono _ _ ih => exact ih

/-- Vanishing inside the open cube determines a budget polynomial on every ray. -/
theorem interior_zero {I : Type} [Fintype I] {w : I → ℕ} {D : ℕ} {p : (I → ℝ) → ℝ}
    (hp : Budget w (fun i z => z i) D p) (h : ∀ z, (∀ i, |z i| < 1) → p z = 0) : p = 0 := by
  funext x
  have near : ∀ᶠ t : ℝ in nhds 0, ∀ i, |t * x i| < 1 := by
    refine Filter.eventually_all.mpr fun i => ?_
    exact (show Continuous fun t : ℝ => |t * x i| by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simp))
  have eq := (analytic_ray hp x).eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_const (v := (0 : ℝ))) isPreconnected_univ (Set.mem_univ 0)
    (near.mono fun t ht => h _ ht)
  simpa using eq (Set.mem_univ (1 : ℝ))

#check interior_zero
#print axioms interior_zero
end
end PartialComposition.Weighted
