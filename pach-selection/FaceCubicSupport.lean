module

public import FaceCubicCompare
public import FaceNeedleBounds

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Needle
open Real Set MeasureTheory

variable {A B c : ℝ}

lemma tangent (hAB : A ≤ B) (hB : 0 < B) (hb : B < 1) (he : c*B ≤ √(1-B^2))
    (x : ℝ) :
    x*affine B (-(1/B)) x ≤ x*density B (-c) x ∧
    x*density A c x ≤ x*affine A (1/B) x ∧
    affine B (-(1/B)) x+affine A (1/B) x ≤ density B (-c) x+density A c x := by
  by_cases hx : x ∈ Ioc (0:ℝ) B
  · have ht : c*x/√(1-x^2) ≤ 1/B*x := by
      rw [div_le_iff₀ (root_pos hb hx)]
      have h₁ := he.trans (sqrt_le_sqrt (sub_le_sub_left (pow_le_pow_left₀ hx.1.le hx.2 2) 1))
      field_simp
      linarith only [mul_le_mul_of_nonneg_right h₁ hx.1.le]
    have hi := mul_le_mul_of_nonneg_left ht hx.1.le
    by_cases hy : x ∈ Ioc (0:ℝ) A
    · simp only [density,affine,indicator_of_mem hx,indicator_of_mem hy,neg_mul,neg_div]
      constructor
      · linarith only [hi]
      constructor <;> linarith only [hi]
    simp only [density,affine,indicator_of_mem hx,indicator_of_notMem hy,neg_mul,neg_div]
    exact ⟨by linarith only [hi],le_rfl,by linarith only [ht]⟩
  have hy : x ∉ Ioc (0:ℝ) A := fun h => hx ⟨h.1,h.2.trans hAB⟩
  simp [density,affine,hx,hy]

lemma support_bounds (ha : 0 < A) (hAB : A ≤ B) (hb : B < 1) (he : c*B ≤ √(1-B^2))
    (hm : (∫ x, x*density B (-c) x) = ∫ x, x*density A c x) :
    1/2 ≤ A/B ∧ B*(1+A/B)^2/2 ≤ (∫ x, density B (-c) x)+(∫ x, density A c x) := by
  have hB := ha.trans_le hAB
  have h₁ := density_integrable hb (-c)
  have h₂ := density_integrable (hAB.trans_lt hb) c
  have h₃ := affine_integrable B (-(1/B))
  have h₄ := affine_integrable A (1/B)
  have hh := tangent hAB hB hb he
  have hs := (integral_mono h₃.2 h₁.2 (fun x => (hh x).1)).trans (hm.trans_le
    (integral_mono h₂.2 h₄.2 (fun x => (hh x).2.1)))
  rw [affine_moment hB.le,affine_moment ha.le] at hs
  constructor
  · apply support_half (div_nonneg ha.le hB.le)
    field_simp at hs ⊢
    linarith only [hs]
  have hu := integral_mono (h₃.1.add h₄.1) (h₁.1.add h₂.1) (fun x => (hh x).2.2)
  simp only [Pi.add_apply] at hu
  rw [integral_add h₃.1 h₄.1,integral_add h₁.1 h₂.1,affine_area hB.le,affine_area ha.le] at hu
  exact le_trans (le_of_eq (by field_simp; ring)) hu

end PachSelection.Orthant.Needle
