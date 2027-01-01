module

public import FaceStarCap

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Star
open Set

lemma Box.cap_nonneg (D : Box) (r : ℚ) : (0:ℝ) ≤ D.cap r := by
  have h : (0:ℚ) ≤ D.cap r := by
    unfold cap; split_ifs
    · exact le_min zero_le_one (le_max_left _ _)
    exact zero_le_one
  exact_mod_cast h

lemma lone {H : ℝ → ℝ → Prop} {a b c x y z : ℝ} (h : ClosedChord H)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hx : 0 < x) (hy : y ≤ 0) (hz : z ≤ 0)
    (he : a*x+b*y+c*z = 0) (h₁ : H (balance b a c x 0) 0) (h₂ : H 0 (balance c a b x 0)) : H y z := by
  have hp := mul_pos ha hx
  have hu := div_nonneg (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hb.le hy)) hp.le
  have hv := div_nonneg (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hc.le hz)) hp.le
  have hh : -(b*y)/(a*x)+ -(c*z)/(a*x) = 1 := by
    rw [← add_div,div_eq_iff hp.ne']; linarith only [he]
  convert h h₁ h₂ hu hv hh using 1 <;> unfold balance <;> field_simp <;> ring

variable {P : Model} {D : Box} {x y z : ℝ}

lemma balancing {a b c : ℝ} (ha : 0 < a) (he : a*x+b*y+c*z = 0) : balance a b c y z = x := by
  rw [balance,div_eq_iff ha.ne']; linarith only [he]

lemma Contains.admissible (h : Contains D P) (hg : Good D) (h₀ : (0:ℝ) ≤ D.top)
    (ha : Admissible P x y z) : P.q x y z ≤ D.top := by
  have hp := lower_pos h.a hg.a
  have hq := lower_pos h.b hg.b
  have hr := lower_pos h.c hg.c
  have he := ha.center
  have h₁ := balancing hp he
  have h₂ : balance P.b P.a P.c x z = y := balancing hq (by linarith only [he])
  have h₃ : balance P.c P.a P.b x y = z := balancing hr (by linarith only [he])
  have hxy (hx : 0 ≤ x) (hy : 0 ≤ y) : P.q x y z ≤ D.top := by
    rw [← h₃]
    exact h.top₃ hg h₀ ⟨hx,ha.hx⟩ ⟨hy,ha.hy⟩ (cap_bound h h.M.1 ⟨hx,ha.hx⟩ ⟨hy,ha.hy⟩ ha.right)
  have hxz (hx : 0 ≤ x) (hz : 0 ≤ z) : P.q x y z ≤ D.top := by
    rw [← h₂]
    exact h.top₂ hg h₀ ⟨hx,ha.hx⟩ ⟨hz,ha.hz⟩ (cap_bound h h.w.1 ⟨hx,ha.hx⟩ ⟨hz,ha.hz⟩ ha.middle)
  have hyz (hy : 0 ≤ y) (hz : 0 ≤ z) : P.q x y z ≤ D.top := by
    rw [← h₁]
    have hd : ((-D.w.hi:ℚ):ℝ) ≤ -P.w := by rw [Rat.cast_neg]; exact neg_le_neg h.w.2
    exact h.top₁ hg h₀ ⟨hy,ha.hy⟩ ⟨hz,ha.hz⟩ (cap_bound h hd ⟨hy,ha.hy⟩ ⟨hz,ha.hz⟩ (by
      rw [← sub_eq_add_neg]; exact ha.left))
  have hz₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hzero : P.q 0 0 0 ≤ D.top := by simpa [Model.q] using h₀
  by_cases hx : 0 < x
  · by_cases hy : 0 ≤ y
    · exact hxy hx.le hy
    by_cases hz : 0 ≤ z
    · exact hxz hx.le hz
    have hu : x ∈ Icc (0:ℝ) 1 := ⟨hx.le,ha.hx⟩
    rw [← h₁]
    refine lone (H := fun y z => P.q (balance P.a P.b P.c y z) y z ≤ D.top)
      (h.left hg _) hp hq hr hx (le_of_not_ge hy) (le_of_not_ge hz) he ?_ ?_
    · rw [show balance P.a P.b P.c (balance P.b P.a P.c x 0) 0 = x by
        apply balancing hp; unfold balance; field_simp; ring]
      exact h.top₂ hg h₀ hu hz₀ (by rw [add_zero]; exact ha.hx.trans (le_add_of_nonneg_right (D.cap_nonneg _)))
    rw [show balance P.a P.b P.c 0 (balance P.c P.a P.b x 0) = x by
      apply balancing hp; unfold balance; field_simp; ring]
    exact h.top₃ hg h₀ hu hz₀ (by rw [add_zero]; exact ha.hx.trans (le_add_of_nonneg_right (D.cap_nonneg _)))
  by_cases hy : 0 < y
  · by_cases hz : 0 ≤ z
    · exact hyz hy.le hz
    have hu : y ∈ Icc (0:ℝ) 1 := ⟨hy.le,ha.hy⟩
    rw [← h₂]
    refine lone (H := fun x z => P.q x (balance P.b P.a P.c x z) z ≤ D.top)
      (h.middle hg _) hq hp hr hy (le_of_not_gt hx) (le_of_not_ge hz) (by linarith only [he]) ?_ ?_
    · rw [show balance P.b P.a P.c (balance P.a P.b P.c y 0) 0 = y by
        apply balancing hq; unfold balance; field_simp; ring]
      exact h.top₁ hg h₀ hu hz₀ (by rw [add_zero]; exact ha.hy.trans (le_add_of_nonneg_right (D.cap_nonneg _)))
    rw [show balance P.b P.a P.c 0 (balance P.c P.b P.a y 0) = y by
      apply balancing hq; unfold balance; field_simp; ring]
    rw [show balance P.c P.b P.a y 0 = balance P.c P.a P.b 0 y by unfold balance; ring]
    exact h.top₃ hg h₀ hz₀ hu (by rw [zero_add]; exact ha.hy.trans (le_add_of_nonneg_right (D.cap_nonneg _)))
  by_cases hz : 0 < z
  · have hu : z ∈ Icc (0:ℝ) 1 := ⟨hz.le,ha.hz⟩
    rw [← h₃]
    refine lone (H := fun x y => P.q x y (balance P.c P.a P.b x y) ≤ D.top)
      (h.right hg _) hr hp hq hz (le_of_not_gt hx) (le_of_not_gt hy) (by linarith only [he]) ?_ ?_
    · rw [show balance P.c P.a P.b (balance P.a P.c P.b z 0) 0 = z by
        apply balancing hr; unfold balance; field_simp; ring]
      rw [show balance P.a P.c P.b z 0 = balance P.a P.b P.c 0 z by unfold balance; ring]
      exact h.top₁ hg h₀ hz₀ hu (by rw [zero_add]; exact ha.hz.trans (le_add_of_nonneg_right (D.cap_nonneg _)))
    rw [show balance P.c P.a P.b 0 (balance P.b P.c P.a z 0) = z by
      apply balancing hr; unfold balance; field_simp; ring]
    rw [show balance P.b P.c P.a z 0 = balance P.b P.a P.c 0 z by unfold balance; ring]
    exact h.top₂ hg h₀ hz₀ hu (by rw [zero_add]; exact ha.hz.trans (le_add_of_nonneg_right (D.cap_nonneg _)))
  have h₄ := mul_nonpos_of_nonneg_of_nonpos hp.le (le_of_not_gt hx)
  have h₅ := mul_nonpos_of_nonneg_of_nonpos hq.le (le_of_not_gt hy)
  have h₆ := mul_nonpos_of_nonneg_of_nonpos hr.le (le_of_not_gt hz)
  have hx₀ := (mul_eq_zero.mp (show P.a*x = 0 by linarith only [he,h₄,h₅,h₆])).resolve_left hp.ne'
  have hy₀ := (mul_eq_zero.mp (show P.b*y = 0 by linarith only [he,h₄,h₅,h₆])).resolve_left hq.ne'
  have hz' := (mul_eq_zero.mp (show P.c*z = 0 by linarith only [he,h₄,h₅,h₆])).resolve_left hr.ne'
  rw [hx₀,hy₀,hz']; exact hzero

end PachSelection.Orthant.Star
