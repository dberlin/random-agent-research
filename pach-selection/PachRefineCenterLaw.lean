module

public import PachRefineCenterMass

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Finset WithLp Metric MeasureTheory
variable {d : ℕ} {Ω : Type} [Fintype Ω] [DecidableEq Ω]
variable (X : Ω → Fin d → ℝ) (p : Ω → ℝ) (r : ℝ) (S : Finset Ω)

def posterior (t : Finset Ω) (j : Ω) := portion p t j / mass p t

lemma mass_pos (hd : 0 < d) (hr : 0 < r) {t} (ht : t ∈ keptCells X p r S) : 0 < mass p t := by
  have pos := mul_pos (ballKappa_pos hd) (pow_pos hr d)
  exact pos_of_mul_pos_right (pos.trans_le (mem_filter.mp ht).2.2)
    (mul_nonneg (by positivity) (size_pos X hd hr S).le)

lemma representative {t} (ht : t ∈ keptCells X p r S) :
    ∃ x : EuclideanSpace ℝ (Fin d), ∀ j, 0 < posterior p t j → ‖toLp 2 (X j)-x‖ ≤ r := by
  have ne : (cell X r S t).Nonempty := by
    by_contra! h
    have pos := (mem_filter.mp ht).2.1
    simp [h] at pos
  obtain ⟨x,hx⟩ := ne
  refine ⟨x,fun j hj => cell_radius X r S hx ?_⟩
  by_contra h
  simp [posterior,portion,h] at hj

lemma posterior_total {t} (hm : 0 < mass p t) : ∑ j, posterior p t j = 1 := by
  rw [show posterior p t = fun j => portion p t j / mass p t from rfl,← sum_div]
  exact div_self hm.ne'

lemma posterior_bound (hd : 0 < d) (hr : 0 < r) (hp : ∀ j, 0 < p j)
    {t} (ht : t ∈ keptCells X p r S) (j : Ω) :
    posterior p t j * (ballKappa d * r^d) ≤ (d:ℝ)^12 * size X r S * p j := by
  have hm := mass_pos X p r S hd hr ht
  have h : portion p t j ≤ p j := by unfold portion; split; exact le_rfl; exact (hp j).le
  rw [posterior,div_mul_eq_mul_div,div_le_iff₀ hm]
  refine (mul_le_mul_of_nonneg_right h (mul_pos (ballKappa_pos hd) (pow_pos hr d)).le).trans ?_
  exact (mul_le_mul_of_nonneg_left (mem_filter.mp ht).2.2 (hp j).le).trans_eq (by ring)

lemma posterior_dom (hd : 0 < d) (hr : 0 < r) (hp : ∀ j, 0 < p j) (j : Ω) :
    (∑ t : ↥(keptCells X p r S), joint X p r S t.val * posterior p t.val j) ≤ p j := by
  have hb := mul_pos (ballKappa_pos hd) (pow_pos hr d)
  refine (sum_attach (keptCells X p r S) (fun t => joint X p r S t * posterior p t j)).le.trans ?_
  let f (t : Finset Ω) := volume.real (cell X r S t) * portion p t j / (ballKappa d * r^d)
  have e (t) (ht : t ∈ keptCells X p r S) : joint X p r S t * posterior p t j = f t := by
    have hm := mass_pos X p r S hd hr ht
    unfold joint posterior f
    field_simp
  rw [sum_congr rfl e]
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun t _ _ =>
    div_nonneg (mul_nonneg measureReal_nonneg (portion_nn p hp t j)) hb.le)).trans ?_
  change (∑ t, volume.real (cell X r S t)*portion p t j/(ballKappa d*r^d)) ≤ p j
  rw [ball_mass X p r S hr.le hb]
  unfold portion
  split
  · exact le_rfl
  exact (hp j).le

lemma covered_mass (hd : 0 < d) (hr : 0 < r) (hp : ∀ j, 0 < p j) (T : Finset Ω)
    (cover : ∀ j, (∃ t : ↥(keptCells X p r S), 0 < posterior p t.val j) → j ∈ T) :
    (∑ t ∈ keptCells X p r S, joint X p r S t) ≤ ∑ j ∈ T, p j := by
  have sum (t : ↥(keptCells X p r S)) : ∑ j ∈ T, posterior p t.val j = 1 := by
    have pos := mass_pos X p r S hd hr t.property
    refine (sum_subset (subset_univ T) (fun j _ miss => ?_)).trans (posterior_total p pos)
    exact le_antisymm (le_of_not_gt fun h => miss (cover j ⟨t,h⟩))
      (div_nonneg (portion_nn p hp t.val j) pos.le)
  have h := sum_le_sum (s := T) (fun j _ => posterior_dom X p r S hd hr hp j)
  rw [sum_comm] at h
  simp only [← mul_sum,sum,mul_one] at h
  exact (sum_attach (keptCells X p r S) (joint X p r S)).symm.le.trans h

end PachSelection.Refine
