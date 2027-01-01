module

public import FaceFGClip

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.NeedleSelection
open Set Real

variable (w : Profile) {t c : ℝ}

lemma profile_ratio {x y : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1) (h : x ≤ y) :
    x*w.val y ≤ y*w.val x ∧ (1-y)*w.val x ≤ (1-x)*w.val y := by
  have hv := w.property.2.2
  constructor
  · let a := x/y
    have ha : 0 ≤ a := (div_pos hx.1 hy.1).le
    have h₁ := hv.2 (Ioo_subset_Icc_self hy) (left_mem_Icc.mpr zero_le_one) ha
      (sub_nonneg.mpr ((div_le_one hy.1).mpr h)) (by unfold a; ring)
    simp only [smul_eq_mul,mul_zero,add_zero] at h₁
    have hh : a*w.val y ≤ w.val x := by
      have he : a*y = x := div_mul_cancel₀ _ hy.1.ne'
      rw [he] at h₁
      exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ((div_le_one hy.1).mpr h))
        (w.property.1 0).1)).trans h₁
    unfold a at hh
    rw [div_mul_eq_mul_div,div_le_iff₀ hy.1,mul_comm (w.val x)] at hh
    exact hh
  let a := (1-y)/(1-x)
  have hx' := sub_pos.mpr hx.2
  have ha : 0 ≤ a := (div_pos (sub_pos.mpr hy.2) hx').le
  have hb : 0 ≤ 1-a := sub_nonneg.mpr ((div_le_one hx').mpr (by linarith only [h]))
  have h₂ := hv.2 (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr zero_le_one) ha hb (by ring)
  have he : a*x+(1-a)*1 = y := by unfold a; field_simp; ring
  simp only [smul_eq_mul,he] at h₂
  have hh := (le_add_of_nonneg_right (mul_nonneg hb (w.property.1 1).1)).trans h₂
  unfold a at hh
  rw [div_mul_eq_mul_div,div_le_iff₀ hx',mul_comm (w.val y)] at hh
  exact hh

def leftCap (w : Profile) (c : ℝ) := w.val c/(2*(1-c))
def rightCap (w : Profile) (c : ℝ) := w.val c/(2*c)

lemma cap_bracket (hc : c ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    (t-c)*(lower w (leftCap w c) 0 t-w.val t/2) ≤ 0 ∧
    0 ≤ (t-c)*(lower w 0 (rightCap w c) t-w.val t/2) := by
  have hp := (w.property.1 c).1
  have hn := (w.property.1 t).1
  have hd := mul_pos (by norm_num : (0:ℝ) < 2) (sub_pos.mpr hc.2)
  have he := mul_pos (by norm_num : (0:ℝ) < 2) hc.1
  have hL : 0 ≤ leftCap w c := div_nonneg hp hd.le
  have hR : 0 ≤ rightCap w c := div_nonneg hp he.le
  rw [lower_eq w hL le_rfl (Ioo_subset_Icc_self ht),lower_eq w le_rfl hR (Ioo_subset_Icc_self ht)]
  unfold sliceLine leftCap rightCap
  rw [mul_zero,add_zero,mul_zero,zero_add,← mul_div_assoc,← mul_div_assoc]
  rcases le_total t c with h|h
  · have hh := profile_ratio w ht hc h
    constructor
    · apply mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
      exact sub_nonneg.mpr (le_min (half_le_self hn) ((le_div_iff₀ hd).mpr (by linarith only [hh.2])))
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
      (sub_nonpos.mpr ((min_le_right _ _).trans ((div_le_iff₀ he).mpr (by linarith only [hh.1]))))
  have hh := profile_ratio w hc ht h
  constructor
  · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h)
      (sub_nonpos.mpr ((min_le_right _ _).trans ((div_le_iff₀ hd).mpr (by linarith only [hh.2]))))
  exact mul_nonneg (sub_nonneg.mpr h)
    (sub_nonneg.mpr (le_min (half_le_self hn) ((le_div_iff₀ he).mpr (by linarith only [hh.1]))))

end PachSelection.Orthant.NeedleSelection
