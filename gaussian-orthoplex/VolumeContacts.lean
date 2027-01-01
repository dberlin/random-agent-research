module

public import VolumePolyhedron
public import VolumeCube

@[expose] public section
open MeasureTheory Set NormedSpace
open scoped RealInnerProductSpace ENNReal

namespace GaussianOrthoplex

variable {α : Type*} [Fintype α] {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin (2 * d)

theorem volume_forces_contact {n : α → E} {h : α → ℝ} {t : ℝ} (ht : 0 < t)
    (hb : Metric.closedBall 0 t ⊆ polyhedron n h)
    (heq : volume (polyhedron n h) = ENNReal.ofReal ((2 * t) ^ d))
    {u : I → E} (hu : ∀ i, ‖u i‖ = 1)
    (hsub : {x | ∀ j, ⟪u j, x⟫ ≤ t} ⊆ polyhedron n h) (j : I) :
    ∃ i, n i ≠ 0 ∧ normalize (n i) = u j ∧ h i = ‖n i‖ * t := by
  by_contra hm
  obtain ⟨x, ε, hε, hball⟩ := missing_face_ball ht hb (hu j) hm
  have he := le_antisymm (measure_mono hsub) (heq.trans_le (tangent_volume_bound hu ht))
  have hf := he.trans heq
  have hp : 0 < volume (polyhedron n h \ {x | ∀ k, ⟪u k, x⟫ ≤ t}) := by
    refine (Metric.isOpen_ball.measure_pos volume ⟨x, Metric.mem_ball_self hε⟩).trans_le (measure_mono ?_)
    intro y hy
    exact ⟨(hball hy).1, fun hh => (hball hy).2 (hh j)⟩
  rw [measure_sdiff hsub (measurable_facets u (fun _ => t)).nullMeasurableSet
    (hf.trans_ne ENNReal.ofReal_ne_top), he, tsub_self] at hp
  exact lt_irrefl _ hp

private theorem direction_outside {u : I → E} (h : ¬Function.Injective u) :
    ∃ w : E, ‖w‖ = 1 ∧ ∀ i, u i ≠ w := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let e : Fin d × Bool ≃ I := Fintype.equivOfCardEq (by simp [Nat.mul_comm])
  let v (j : I) := if (e.symm j).2 then -b (e.symm j).1 else b (e.symm j).1
  have hs : IsSignedONB v := ⟨b, e, fun _ _ => by simp only [v, Equiv.symm_apply_apply]⟩
  have hv (j : I) : ‖v j‖ = 1 := by unfold v; split <;> simp only [norm_neg, b.orthonormal.1]
  by_contra! hall
  choose f hf using fun j => hall (v j) (hv j)
  have hinj : Function.Injective f := fun i j hij => signed_directions_injective hs
    ((hf i).symm.trans ((congrArg u hij).trans (hf j)))
  have hsur := Finite.surjective_of_injective hinj
  apply h
  intro i j hij
  obtain ⟨k, rfl⟩ := hsur i
  obtain ⟨l, rfl⟩ := hsur j
  rw [hf, hf] at hij
  exact congrArg f (signed_directions_injective hs hij)

theorem tangent_volume_eq_injective {u : I → E} (hu : ∀ i, ‖u i‖ = 1) {t : ℝ} (ht : 0 < t)
    (heq : volume {x | ∀ i, ⟪u i, x⟫ ≤ t} = ENNReal.ofReal ((2 * t) ^ d)) :
    Function.Injective u := by
  by_contra hn
  obtain ⟨w, hw, hmiss⟩ := direction_outside hn
  obtain ⟨i, j, he, hij⟩ := Function.not_injective_iff.mp hn
  let v := Function.update u i w
  have hv (k : I) : ‖v k‖ = 1 := by
    by_cases hk : k = i
    · subst k; simpa only [v, Function.update_self] using hw
    · simpa only [v, Function.update_of_ne hk] using hu k
  have hs : {x | ∀ k, ⟪v k, x⟫ ≤ t} ⊆ polyhedron u (fun _ => t) := by
    intro x hx k
    by_cases hk : k = i
    · rw [hk, he]
      simpa only [v, Function.update_of_ne hij.symm] using hx j
    · simpa only [v, Function.update_of_ne hk] using hx k
  have hb : Metric.closedBall 0 t ⊆ polyhedron u (fun _ => t) := by
    intro x hx k
    have hle := (le_abs_self _).trans (abs_real_inner_le_norm (u k) x)
    rw [hu, one_mul] at hle
    exact hle.trans (mem_closedBall_zero_iff.mp hx)
  obtain ⟨k, _, hk, _⟩ := volume_forces_contact ht hb heq hv hs i
  rw [normalize_eq_self_of_norm_eq_one (hu k)] at hk
  exact hmiss k (hk.trans (Function.update_self _ _ _))

end GaussianOrthoplex
