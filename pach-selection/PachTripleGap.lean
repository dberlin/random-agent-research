module

public import PachTripleStart

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights

lemma triple_identity {n : ℕ} : (1+s n)*(2/((n:ℝ)+2)) = 2*s n := by
  unfold s
  field_simp
  ring

lemma triple_weight_range {n : ℕ} (F : FacetWeights n) (hm : F.M ≤ 1) :
    2*F.U ≤ 1+s n := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty F.y
  rw [show F.U = F.y i from hi,F.y_eq]
  linarith only [F.half_weight hm i,mul_nonneg (sub_nonneg.mpr (F.weight_lt i).le)
    (show 0 ≤ s n by unfold s; positivity),show 0 ≤ s n by unfold s; positivity]

/-- The supporting-line remainder of the rational pair bound is an
exact nonnegative square. -/
lemma triple_remainder {s L x r y : ℝ} (hL : (1+s)*(1-L) = 4*s)
    (hy : (1-r)*(2*y) = r*(1-x)) :
    L*(1-r)*(x+2*y-3*s) =
      (1-2*r)*(L*(x-s)+(1+s)*r-2*s) + 2*(1+s)*(r-(1-L)/2)^2 := by
  linear_combination L*hy + ((L-1)/2+r)*hL

lemma triple_scalar {s L U r x y : ℝ} (hs : 0 < s) (hL : 0 < L)
    (he : (1+s)*(1-L) = 4*s) (hU : 0 ≤ U) (hu : 2*U ≤ 1+s)
    (hr : 0 ≤ r) (hr' : r < 1) (hx : -1 ≤ x) (hx' : x ≤ 1)
    (hy : (1-r)*(2*y) = r*(1-x))
    (hY : (1+s)*r-2*s ≤ 2*U)
    (hp : 0 < L*(x-s)+(1+s)*r-2*s) (hP : L*(2*U) ≤ L*(x-s)+(1+s)*r-2*s) :
    0 ≤ y ∧ 0 ≤ x+y ∧ 3*s < x+2*y ∧ L*U/4 ≤ x+2*y-3*s := by
  have hy₀ : 0 ≤ y := by
    apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hr')
    linarith only [hy,mul_nonneg hr (sub_nonneg.mpr hx')]
  have hL₁ : L ≤ 1 := by
    apply le_of_mul_le_mul_left _ (show 0 < 1+s by positivity)
    linarith
  have hgap (h : 1/2 ≤ r) : 1 ≤ x+2*y := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hr')
    linarith only [hy,mul_nonneg (show 0 ≤ 2*r-1 by linarith) (sub_nonneg.mpr hx')]
  refine ⟨hy₀,?_⟩
  rcases le_or_gt (1/2) r with h|h
  · have hl : L*(1+s) ≤ x+2*y-3*s := by linarith only [he,hgap h]
    exact ⟨by linarith [hgap h],by linarith [mul_pos hL (show 0 < 1+s by positivity)],
      by linarith [mul_le_mul_of_nonneg_left hu hL.le,mul_nonneg hL.le hU]⟩
  have hr₀ : 0 < 1-2*r := by linarith
  have hd := triple_remainder he hy
  have hs₀ : 0 < x+2*y-3*s := by
    apply pos_of_mul_pos_right _ (mul_pos hL (sub_pos.mpr hr')).le
    linarith only [hd,mul_pos hr₀ hp,mul_nonneg (show 0 ≤ 1+s by positivity) (sq_nonneg (r-(1-L)/2))]
  have hx₀ : -s ≤ x := by
    have h₁ := mul_le_mul_of_nonneg_left hY hL.le
    have h₂ := mul_nonneg (sub_nonneg.mpr hL₁)
      (mul_nonneg (show 0 ≤ 1+s by positivity) (sub_nonneg.mpr h.le))
    apply le_of_mul_le_mul_left _ hL
    linarith only [hP,h₁,h₂,he]
  refine ⟨by linarith,by linarith,?_⟩
  apply le_of_mul_le_mul_left _ hL
  have h₁ : L*(1-r)*(x+2*y-3*s) ≤ L*(x+2*y-3*s) := by
    linarith only [mul_nonneg (mul_nonneg hL.le hr) hs₀.le]
  rcases le_total (L/2) (1-2*r) with h₂|h₂
  · linarith only [h₁,hd,mul_le_mul h₂ hP (mul_nonneg hL.le (by positivity)) hr₀.le,
      mul_nonneg (sq_nonneg L) hU,mul_nonneg (show 0 ≤ 1+s by positivity) (sq_nonneg (r-(1-L)/2))]
  · have h₃ := pow_le_pow_left₀ (show 0 ≤ L/4 by positivity)
      (show L/4 ≤ r-(1-L)/2 by linarith) 2
    linarith only [h₁,hd,mul_pos hr₀ hp,mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 1+s by positivity),
      mul_le_mul_of_nonneg_left hu (sq_nonneg L)]

end PachSelection.FacetWeights
