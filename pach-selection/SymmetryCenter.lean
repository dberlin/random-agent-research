module

public import SymmetryProfile
public import SymmetryChords

@[expose] public section
noncomputable section
namespace PachSelection.OrthantWitness.Symmetry
open MeasureTheory Filter
variable {d : ℕ} {C : Set (V d)}

private lemma witness {X : Type*} [MeasureSpace X] {f : X → ℝ} {A b : ℝ}
    (hf : Integrable f) (hn : ∀ x, 0 ≤ f x) (hb : ∀ x, f x ≤ A)
    (hp : 0 < ∫ x, f x) (bound : b * (∫ x, f x) ≤ ∫ x, f x ^ 2) : ∃ x, b ≤ f x := by
  by_contra! bad
  let g := fun x => b * f x - f x ^ 2
  have pos (x : X) (hx : f x ≠ 0) : 0 < g x := by
    unfold g
    rw [sq,← sub_mul]
    exact mul_pos (sub_pos.mpr (bad x)) (lt_of_le_of_ne (hn x) (Ne.symm hx))
  have nn : 0 ≤ g := by
    intro x
    by_cases hx : f x = 0
    · change 0 ≤ b * f x - f x ^ 2
      simp [hx]
    · exact (pos x hx).le
  have hi : Integrable (fun x => f x ^ 2) := by
    simp only [sq]
    exact hf.mul_bdd hf.aestronglyMeasurable (c:=A) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hn x)]; exact hb x)
  have h : 0 < ∫ x, g x := by
    apply (integral_pos_iff_support_of_nonneg nn ((hf.const_mul b).sub hi)).mpr
    refine lt_of_lt_of_le ((integral_pos_iff_support_of_nonneg hn hf).mp hp) (measure_mono ?_)
    exact fun x hx => (pos x hx).ne'
  rw [show g = fun x => b * f x - f x ^ 2 from rfl,integral_sub (hf.const_mul b) hi,
    integral_const_mul] at h
  exact bound.not_gt (sub_pos.mp h)

theorem chord_energy (hd : 0 < d) (hc : IsCompact C) (hv : Convex ℝ C)
    (hp : 0 < volume.real C) :
    symmetryFactor d * volume.real C * (∫ x, chord C x) ≤ ∫ x, chord C x ^ 2 := by
  have e : overlap C = fun x => difference C x / volume.real C :=
    funext fun x => by rw [difference_at hc]; rfl
  have hi : Integrable (overlap C) := by
    rw [e]
    exact ((mark_integrable hc).integrable_convolution (ContinuousLinearMap.mul ℝ ℝ)
      (reflected hc)).div_const _
  have hsum : (∫ x, overlap C x) = volume.real C := by
    rw [e,integral_div,difference_total hc,sq,mul_div_cancel_right₀ _ hp.ne']
  have h := cone_comparison hd (fun x => (overlap_bounds hc hp x).1)
    (fun x => (overlap_bounds hc hp x).2) hi (hsum.symm ▸ hp) (ratio_mono hd hc hv hp)
  rw [hsum,e] at h
  simp only [div_pow,integral_div] at h
  rw [chord_total hc,energy_eq hc]
  exact (le_div_iff₀ (pow_pos hp 2)).mp h

/-- Exact attainment, including the endpoint not required in the
    supremum formulation of Fu–Li Corollary 3.7. -/
theorem attained (d : ℕ) : CoreBound d (symmetryFactor d) := by
  by_cases hd : d = 0
  · subst d
    simpa [symmetryFactor] using elementary_core 0
  intro C hc hv hi
  have hp : 0 < volume.real C := ENNReal.toReal_pos
    ((isOpen_interior.measure_pos volume hi).trans_le (measure_mono interior_subset)).ne' hc.measure_lt_top.ne
  have hf : Integrable (chord C) := (mark_integrable hc).integrable_convolution _ (mark_integrable hc)
  obtain ⟨x,hx⟩ := witness hf (fun x => (chord_bounds hc x).1) (fun x => (chord_bounds hc x).2)
    (by rw [chord_total hc]; positivity) (chord_energy (Nat.pos_of_ne_zero hd) hc hv hp)
  rw [chord_at hc] at hx
  exact ⟨_,hx⟩

end PachSelection.OrthantWitness.Symmetry
