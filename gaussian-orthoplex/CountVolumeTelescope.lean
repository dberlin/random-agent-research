module

public import CountVolumeVariation
public import VolumeBounded

@[expose] public section
open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace

namespace GaussianOrthoplex.Count

variable {d m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin m

def ControlsTangent (u : I → E) (R : ℝ) : Prop :=
  1 < R ∧ polyhedron u (fun _ => 1) ⊆ Metric.closedBall 0 R ∧
    ∀ v : ℝ → I → E, (∀ j, Tendsto (fun r => v r j) (𝓝 0) (𝓝 (u j))) →
      ∀ᶠ r in 𝓝 (0 : ℝ), ∀ a : I → ℝ, (∀ i, a i ≤ 2) → polyhedron (v r) a ⊆ Metric.closedBall 0 R

theorem exists_tangent_control {u : I → E} (hb : Bornology.IsBounded (polyhedron u (fun _ => 1))) :
    ∃ R : ℝ, ControlsTangent u R := by
  obtain ⟨c, hc, hh⟩ := bounded_tangent_coercive hb
  let R := max (4 / c) 2
  have hR : Metric.closedBall (0 : E) (4 / c) ⊆ Metric.closedBall 0 R :=
    Metric.closedBall_subset_closedBall (le_max_left _ _)
  refine ⟨R, lt_of_lt_of_le one_lt_two (le_max_right _ _), ?_, ?_⟩
  · exact (perturbed_body_bound (v := u) hc hh (fun i => by
      rw [sub_self, norm_zero]; exact (half_pos hc).le) (fun _ => one_le_two)).trans hR
  · intro v hv
    have he : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ i, ‖u i - v r i‖ ≤ c / 2 := by
      refine eventually_all.mpr fun i => ?_
      have h := ((tendsto_const_nhds (x := u i)).sub (hv i)).norm
      rw [sub_self, norm_zero] at h
      exact (h.eventually (gt_mem_nhds (half_pos hc))).mono fun _ h' => h'.le
    exact he.mono fun _ hr a ha => (perturbed_body_bound hc hh hr ha).trans hR

theorem volume_variation {u : I → E} (hu : ∀ j, ‖u j‖ = 1) (hinj : Function.Injective u)
    {R : ℝ} (hR : ControlsTangent u R) {v : ℝ → I → E} {a b : ℝ → I → ℝ} {D : I → ℝ}
    (hv : ∀ j, Tendsto (fun r => v r j) (𝓝 0) (𝓝 (u j)))
    (ha : ∀ j, Tendsto (fun r => a r j) (𝓝 0) (𝓝 1))
    (hb : ∀ j, Tendsto (fun r => b r j) (𝓝 0) (𝓝 1))
    (hD : ∀ j, Tendsto (fun r => (b r j - a r j) / r) (𝓝[≠] 0) (𝓝 (D j))) :
    Tendsto (fun r => (volume.real (polyhedron (v r) (b r)) - volume.real (polyhedron (v r) (a r))) / r)
      (𝓝[≠] 0) (𝓝 (∑ i, D i * volumeSection u R i 1)) := by
  let c (s : Finset I) (r : ℝ) (j : I) := if j ∈ s then b r j else a r j
  have hc (s : Finset I) (j : I) : Tendsto (fun r => c s r j) (𝓝 0) (𝓝 1) := by
    by_cases hj : j ∈ s
    · simpa only [c, ite_eq_left hj] using hb j
    · simpa only [c, ite_eq_right hj] using ha j
  have he (s : Finset I) : ∀ᶠ r in 𝓝[≠] (0 : ℝ),
      polyhedron (v r) (c s r) ⊆ Metric.closedBall 0 R := by
    have h2 : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ j, c s r j ≤ 2 := eventually_all.mpr fun j =>
      ((hc s j).eventually (gt_mem_nhds one_lt_two)).mono fun _ hr => hr.le
    exact (((hR.2.2 v hv).and h2).mono fun r hr => hr.1 (c s r) hr.2).filter_mono nhdsWithin_le_nhds
  have h (s : Finset I) : Tendsto (fun r => (volume.real (polyhedron (v r) (c s r)) -
      volume.real (polyhedron (v r) (a r))) / r) (𝓝[≠] 0) (𝓝 (∑ i ∈ s, D i * volumeSection u R i 1)) := by
    induction s using Finset.induction_on with
    | empty =>
      have hz (r : ℝ) : c ∅ r = a r := by funext j; simp [c]
      simp only [hz, sub_self, zero_div, Finset.sum_empty]
      exact tendsto_const_nhds
    | @insert i s hi ih =>
      have h₁ (r : ℝ) : Function.update (c s r) i (b r i) = c (insert i s) r := by
        funext j
        by_cases hj : j = i
        · subst j; simp [c]
        · simp [c, hj]
      have h₂ (r : ℝ) : Function.update (c s r) i (a r i) = c s r := by
        funext j
        by_cases hj : j = i
        · subst j; simp [c, hi]
        · rw [Function.update_of_ne hj]
      have hsub : ∀ᶠ r in 𝓝[≠] (0 : ℝ), ∀ z ∈ ({a r i, b r i} : Set ℝ),
          polyhedron (v r) (Function.update (c s r) i z) ⊆ Metric.closedBall 0 R := by
        filter_upwards [he s, he (insert i s)] with r hr hr' z hz
        rcases Set.mem_insert_iff.mp hz with h | h
        · rw [h, h₂]; exact hr
        · rw [Set.mem_singleton_iff.mp h, h₁]; exact hr'
      rw [Finset.sum_insert hi]
      refine ((volume_single_variation hu hinj hR.2.1 i hv (hc s) (ha i) (hb i) (hD i) hsub).add ih).congr'
        (Eventually.of_forall fun r => ?_)
      rw [h₁, h₂]
      ring
  have hfull (r : ℝ) : c Finset.univ r = b r := by funext j; simp [c]
  simpa only [hfull] using h Finset.univ

end GaussianOrthoplex.Count
