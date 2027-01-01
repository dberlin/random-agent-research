module

public import FaceFGFamily

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.NeedleSelection
open MeasureTheory Set Filter Real Metric
open scoped Topology
variable {K : Set Plane}

lemma law_dist {p : Law} (hp : p ∈ family K) (f g : Test) {c : ℝ} (hc : ∀ x ∈ K, dist (f x) (g x) ≤ c) :
    dist (p f) (p g) ≤ c := by
  have ht : IsClosed {q : Law | dist (q f) (q g) ≤ c} :=
    isClosed_le ((continuous_apply f).dist (continuous_apply g)) continuous_const
  refine closure_minimal ?_ ht hp
  rintro _ ⟨B,rfl⟩
  have h := B.bound (f-g) (c := c) (fun x hx => (Real.dist_eq _ _).symm.trans_le (hc x hx))
  have he : B.law (f-g) = B.law f-B.law g := by
    simp only [Body.law,ContinuousMap.sub_apply]
    rw [integral_sub (f.continuous.continuousOn.integrableOn_compact B.compact)
      (g.continuous.continuousOn.integrableOn_compact B.compact),sub_div]
  rw [he] at h
  exact (Real.dist_eq _ _).trans_le h

lemma continuous_test {X : Type*} [TopologicalSpace X] (hk : IsCompact K)
    {p : X → Law} (hp : Continuous p) (hs : ∀ x, p x ∈ family K) (F : X → Test)
    (hf : Continuous (fun z : X × Plane => F z.1 z.2)) : Continuous fun x => p x (F x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε/2 := by positivity
  have h₀ : ∀ᶠ y in 𝓝 x, ∀ z ∈ K, dist (F y z) (F x z) ≤ ε/2 := by
    apply hk.eventually_forall_of_forall_eventually
    intro z _
    have hh := hf.dist ((F x).continuous.comp continuous_snd)
    exact hh.continuousAt.eventually (ge_mem_nhds (by simpa using he))
  have h₁ : Continuous (fun y => p y (F x)) := (continuous_apply _).comp hp
  filter_upwards [h₀,Metric.tendsto_nhds.mp (h₁.continuousAt (x := x)) (ε/2) he] with y hy hy'
  exact (dist_triangle _ (p y (F x)) _).trans_lt ((add_lt_add_of_le_of_lt
    (law_dist (hs y) _ _ hy) hy').trans_eq (add_halves ε))

end PachSelection.Orthant.NeedleSelection
