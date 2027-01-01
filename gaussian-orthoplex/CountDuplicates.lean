module

public import Mathlib

@[expose] public section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace

namespace GaussianOrthoplex.Count

variable {d m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin m

theorem fresh_direction (hd : 2 ≤ d) (u : I → E) :
    ∃ w : E, ‖w‖ = 1 ∧ ∀ i, u i ≠ w := by
  have hr : 1 < Module.rank ℝ E := Module.one_lt_rank_of_one_lt_finrank (by
    rw [finrank_euclideanSpace_fin]; exact hd)
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, hd⟩
  have hne : i ≠ j := by intro h; exact Nat.zero_ne_one (congrArg Fin.val h)
  have hs (k : Fin d) : b k ∈ Metric.sphere (0 : E) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, b.orthonormal.1]
  have hinf := (isPreconnected_sphere hr (0 : E) 1).infinite_of_nontrivial
    ⟨b i, hs i, b j, hs j, fun he => hne (b.orthonormal.linearIndependent.injective he)⟩
  by_contra! hall
  apply hinf
  apply (finite_range u).subset
  intro w hw
  rw [Metric.mem_sphere, dist_zero_right] at hw
  exact hall w hw

private theorem fresh_cut_positive (μ : Measure E) [Measure.IsOpenPosMeasure μ]
    {u : I → E} (hu : ∀ i, ‖u i‖ = 1) {t : ℝ} (ht : 0 < t)
    {w : E} (hw : ‖w‖ = 1) (hf : ∀ i, u i ≠ w) :
    0 < μ {x | (∀ j, ⟪u j, x⟫ < t) ∧ t < ⟪w, x⟫} := by
  have ho : IsOpen {x : E | ∀ j, ⟪u j, x⟫ < t} := by
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_const.inner continuous_id) continuous_const
  have hi : IsOpen {x : E | t < ⟪w, x⟫} :=
    isOpen_lt continuous_const (continuous_const.inner continuous_id)
  have he : ∀ᶠ s in 𝓝[>] t, ∀ j, s * ⟪u j, w⟫ < t := by
    refine eventually_all.mpr fun j => ?_
    have hlt : ⟪u j, w⟫ < 1 := lt_of_le_of_ne (real_inner_le_one_of_norm_eq_one (hu j) hw)
      (fun heq => hf j ((inner_eq_one_iff_of_norm_eq_one (hu j) hw).mp heq))
    have hc : Continuous (fun s : ℝ => s * ⟪u j, w⟫) := by fun_prop
    exact mem_nhdsWithin_of_mem_nhds ((isOpen_lt hc continuous_const).mem_nhds
      (mul_lt_of_lt_one_right ht hlt))
  obtain ⟨s, hs, hle⟩ := (eventually_mem_nhdsWithin.and he).exists
  refine (ho.inter hi).measure_pos μ ⟨s • w, fun j => ?_, ?_⟩
  · rw [real_inner_smul_right]
    exact hle j
  · change t < ⟪w, s • w⟫
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hw, one_pow, mul_one]
    exact hs

theorem minimizing_tuple_injective (hd : 2 ≤ d) (μ : Measure E) [Measure.IsOpenPosMeasure μ]
    {u : I → E} (hu : ∀ i, ‖u i‖ = 1) {t : ℝ} (ht : 0 < t)
    (hfinit : μ {x | ∀ i, ⟪u i, x⟫ ≤ t} ≠ ⊤)
    (hmin : ∀ v : I → E, (∀ i, ‖v i‖ = 1) →
      μ {x | ∀ i, ⟪u i, x⟫ ≤ t} ≤ μ {x | ∀ i, ⟪v i, x⟫ ≤ t}) :
    Function.Injective u := by
  by_contra h
  obtain ⟨w, hw, hf⟩ := fresh_direction hd u
  obtain ⟨i, j, he, hij⟩ := Function.not_injective_iff.mp h
  let v := Function.update u i w
  have hv : ∀ k, ‖v k‖ = 1 := by
    intro k
    by_cases hk : k = i
    · subst k
      simpa only [v, Function.update_self] using hw
    · simpa only [v, Function.update_of_ne hk] using hu k
  let A (a : I → E) := {x | ∀ k, ⟪a k, x⟫ ≤ t}
  have hsub : A v ⊆ A u := by
    intro x hx k
    by_cases hk : k = i
    · rw [hk, he]
      simpa only [v, Function.update_of_ne hij.symm] using hx j
    · simpa only [v, Function.update_of_ne hk] using hx k
  have hmeas : MeasurableSet (A v) := by
    unfold A
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun _ =>
      (isClosed_le (continuous_const.inner continuous_id) continuous_const).measurableSet
  have hp : 0 < μ (A u \ A v) := by
    refine (fresh_cut_positive μ hu ht hw hf).trans_le (measure_mono ?_)
    intro x hx
    refine ⟨fun k => (hx.1 k).le, fun hxv => hx.2.not_ge ?_⟩
    simpa only [v, Function.update_self] using hxv i
  have hf' : μ (A v) ≠ ⊤ := ne_top_of_le_ne_top hfinit (measure_mono hsub)
  rw [measure_sdiff hsub hmeas.nullMeasurableSet hf', tsub_eq_zero_of_le (hmin v hv)] at hp
  exact lt_irrefl _ hp

end GaussianOrthoplex.Count
