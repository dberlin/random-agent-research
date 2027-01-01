module

public import PlanarCuts

@[expose] public section
noncomputable section
namespace PachSelection.OppositeThirds
open Real Set MeasureTheory

lemma point_opposite (θ h t : ℝ) : point (θ+π) (-h) (-t) = point θ h t := by
  ext i; fin_cases i <;> simp [point]

/-- On the open upper side the angular lift has no ambiguity at either
horizontal endpoint. -/
lemma upper_parameter {θ h : ℝ} (t : ℝ) {x : Plane} (hx : h < height θ x) :
    ∃ w ∈ Ioo (0:ℝ) π, ∃ r : ℝ, 0 < r ∧ x = point θ h t + r • direction (θ+w) := by
  obtain ⟨u,hu,r,hr,he⟩ := polar_cover (point θ h t) θ x
  rw [he,height_add,height_base,height_smul,height_direction] at hx
  have hs : 0 < r*sin (u-θ) := by linarith only [hx]
  have hp := pos_of_mul_pos_right hs hr
  have hw : u-θ < π := by
    by_contra! h
    have hn := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr h)
      (show u-θ-π ≤ π by linarith only [hu.2])
    rw [Real.sin_sub_pi] at hn
    linarith only [hp,hn]
  refine ⟨u-θ,⟨sub_pos.mpr hu.1,hw⟩,r,hr.lt_of_ne (fun e => ?_),?_⟩
  · rw [← e,zero_mul] at hs; exact lt_irrefl _ hs
  · rw [show θ+(u-θ) = u by ring]; exact he

lemma wedge_angle {θ h t u w r : ℝ} (hu : u ∈ Icc (0:ℝ) π) (hw : w ∈ Ioo (0:ℝ) π)
    (hr : 0 < r) {x : Plane} (he : x = point θ h t + r • direction (θ+w))
    (hx : h < height θ x) : x ∈ wedge θ h t u ↔ w ≤ u := by
  change h ≤ height θ x ∧ height (θ+u) x ≤ h*cos u+t*sin u ↔ _
  rw [and_iff_right hx.le,he,height_ray]
  constructor
  · intro hh
    by_contra! hn
    have h₁ := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hn) (show w-u < π by linarith only [hw.2,hu.1])
    linarith only [hh,mul_pos hr h₁]
  · intro h
    have h₁ := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr h)
      (show u-w ≤ π by linarith only [hw.1,hu.2])
    rw [show w-u = -(u-w) by ring,Real.sin_neg]
    linarith only [mul_nonneg hr.le h₁]

def tailWedge (θ h t u : ℝ) := {x | h ≤ height θ x} \ wedge θ h t u

lemma tail_mass (μ : Measure Plane) [IsProbabilityMeasure μ] (θ h t u : ℝ) :
    μ.real (tailWedge θ h t u) = upper μ θ h - leftMass μ θ h t u := by
  have hs : wedge θ h t u ⊆ {x | h ≤ height θ x} := fun _ hx => hx.1
  have he : tailWedge θ h t u ∪ wedge θ h t u = {x | h ≤ height θ x} := sdiff_union_of_subset hs
  have hd : Disjoint (tailWedge θ h t u) (wedge θ h t u) := Set.disjoint_left.mpr fun _ hx => hx.2
  rw [eq_sub_iff_add_eq,upper,leftMass,← measureReal_union hd (wedge_closed _ _ _ _).measurableSet,he]

lemma wedge_to_arcs {θ h t u : ℝ} (hu : u ∈ Icc (0:ℝ) π) :
    wedge θ h t u ⊆ sector (point θ h t) θ (θ+u) ∪ {x | height θ x = h} ∧
    tailWedge θ h t u ⊆ sector (point θ h t) (θ+u) (θ+π) ∪ {x | height θ x = h} := by
  constructor
  · intro x hx
    rcases hx.1.eq_or_lt with e | e
    · exact Or.inr e.symm
    obtain ⟨w,hw,r,hr,he⟩ := upper_parameter t e
    have hwu := (wedge_angle hu hw hr he e).mp hx
    exact Or.inl ⟨θ+w,⟨by linarith only [hw.1],by linarith only [hwu]⟩,r,hr.le,he⟩
  · intro x hx
    rcases (show h ≤ height θ x from hx.1).eq_or_lt with e | e
    · exact Or.inr e.symm
    obtain ⟨w,hw,r,hr,he⟩ := upper_parameter t e
    have hwu := lt_of_not_ge (fun h => hx.2 ((wedge_angle hu hw hr he e).mpr h))
    exact Or.inl ⟨θ+w,⟨by linarith only [hwu],by linarith only [hw.2]⟩,r,hr.le,he⟩

/-- The middle arc can be reflex. Bound its complement by the two
unconditional outer cuts and one null line, not by convexity. -/
theorem three_arcs {μ : Measure Plane} [IsProbabilityMeasure μ] (H : RegularLaw μ)
    {θ h t u v : ℝ} (hu : u ∈ Icc (0:ℝ) π) (hv : v ∈ Icc (0:ℝ) π)
    (hL : leftMass μ θ h t u = 1/3)
    (hR : upper μ (θ+π) (-h) - leftMass μ (θ+π) (-h) (-t) (π-v) = 1/3) :
    let p := point θ h t
    1/3 ≤ μ.real (sector p θ (θ+u)) ∧
    1/3 ≤ μ.real (sector p (θ+u) (θ+2*π-v)) ∧
    1/3 ≤ μ.real (sector p (θ+2*π-v) (θ+2*π)) := by
  intro p
  let U := wedge θ h t u
  let V := tailWedge (θ+π) (-h) (-t) (π-v)
  let Z := {x | height θ x = h}
  let M := sector p (θ+u) (θ+2*π-v)
  have hU : μ.real U = 1/3 := hL
  have hV : μ.real V = 1/3 := (tail_mass μ _ _ _ _).trans hR
  have hZ : μ.real Z = 0 := H.line θ h
  have hv' : π-v ∈ Icc (0:ℝ) π := ⟨sub_nonneg.mpr hv.2,by linarith only [hv.1]⟩
  have h₁ : U ⊆ sector p θ (θ+u) ∪ Z := (wedge_to_arcs hu).1
  have h₂ : V ⊆ sector p (θ+2*π-v) (θ+2*π) ∪ Z := by
    have he := (wedge_to_arcs (θ := θ+π) (h := -h) (t := -t) hv').2
    rw [point_opposite,show θ+π+(π-v) = θ+2*π-v by ring,show θ+π+π = θ+2*π by ring] at he
    simpa only [height_opposite,neg_inj] using he
  have hall : (univ : Set Plane) ⊆ (U ∪ V) ∪ M ∪ Z := by
    intro x _
    rcases lt_trichotomy h (height θ x) with hx | hx | hx
    · by_cases hn : x ∈ U
      · exact Or.inl (Or.inl (Or.inl hn))
      exact Or.inl (Or.inr (sector_mono le_rfl (show θ+π ≤ θ+2*π-v by linarith only [hv.2])
        (((wedge_to_arcs (θ := θ) (h := h) (t := t) hu).2 ⟨hx.le,hn⟩).resolve_right hx.ne')))
    · exact Or.inr hx.symm
    · have hx' : -h < height (θ+π) x := by rw [height_opposite]; exact neg_lt_neg hx
      by_cases h' : x ∈ wedge (θ+π) (-h) (-t) (π-v)
      · have he := ((wedge_to_arcs hv').1 h').resolve_right hx'.ne'
        rw [point_opposite,show θ+π+(π-v) = θ+2*π-v by ring] at he
        exact Or.inl (Or.inr (sector_mono (by linarith only [hu.2]) le_rfl he))
      exact Or.inl (Or.inl (Or.inr ⟨hx'.le,h'⟩))
  have hm := (measureReal_mono (μ := μ) hall).trans ((measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)) le_rfl))
  rw [probReal_univ,hU,hV,hZ] at hm
  have hl := (measureReal_mono (μ := μ) h₁).trans (measureReal_union_le _ _)
  have hr := (measureReal_mono (μ := μ) h₂).trans (measureReal_union_le _ _)
  exact ⟨by linarith only [hl,hU,hZ],by change 1/3 ≤ μ.real M; linarith only [hm],
    by linarith only [hr,hV,hZ]⟩

end PachSelection.OppositeThirds
