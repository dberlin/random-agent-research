module

public import Mathlib

@[expose] public section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace

namespace GaussianOrthoplex

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin (2 * d)

private theorem fresh_direction {u : I → E} (h : ¬Function.Injective u) :
    ∃ w : E, ‖w‖ = 1 ∧ ∀ i, u i ≠ w := by
  by_contra! hall
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let v (p : Fin d × Bool) := if p.2 then -b p.1 else b p.1
  have hv (p : Fin d × Bool) : ‖v p‖ = 1 := by
    unfold v
    split <;> simp only [norm_neg, b.orthonormal.1]
  have hinj : Function.Injective v := by
    rintro ⟨i, a⟩ ⟨j, c⟩ he
    have hh := congrArg (fun x => ⟪b i, x⟫) he
    have hb := orthonormal_iff_ite.mp b.orthonormal
    by_cases hij : i = j
    · subst j
      cases a <;> cases c <;> first | rfl | norm_num [v, inner_neg_right, hb] at hh
    · cases a <;> cases c <;> norm_num [v, inner_neg_right, hb, hij] at hh
  choose f hf using fun p => hall (v p) (hv p)
  have hf' : Function.Injective f := fun p q hp =>
    hinj ((hf p).symm.trans ((congrArg u hp).trans (hf q)))
  have hsur := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf', by simp [Nat.mul_comm]⟩).2
  apply h
  intro i j hij
  obtain ⟨p, rfl⟩ := hsur i
  obtain ⟨q, rfl⟩ := hsur j
  rw [hf, hf] at hij
  exact congrArg f (hinj hij)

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

/-- Even in dimension one, a repeated normal can be replaced by a fresh signed
coordinate direction, strictly reducing the mass. -/
theorem minimizing_tuple_injective (μ : Measure E) [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
    {u : I → E} (hu : ∀ i, ‖u i‖ = 1) {t : ℝ} (ht : 0 < t)
    (hmin : ∀ v : I → E, (∀ i, ‖v i‖ = 1) →
      μ.real {x | ∀ i, ⟪u i, x⟫ ≤ t} ≤ μ.real {x | ∀ i, ⟪v i, x⟫ ≤ t}) :
    Function.Injective u := by
  by_contra h
  obtain ⟨w, hw, hf⟩ := fresh_direction h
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
  have hr : 0 < μ.real (A u \ A v) := ENNReal.toReal_pos hp.ne' (measure_ne_top μ _)
  rw [measureReal_sdiff hsub hmeas] at hr
  exact (sub_pos.mp hr).not_ge (hmin v hv)

end GaussianOrthoplex
