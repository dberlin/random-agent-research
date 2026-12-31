module

public import PachArcConvex

@[expose] public section
noncomputable section
namespace PachSelection.Orthant
open Real

lemma arc_fraction {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : 0 < y) (hy' : y ≤ 1) :
    arcsin x ≤ x/y*arcsin y := by
  have h := arc_scale (show y ∈ Set.Icc (0:ℝ) 1 from ⟨hy.le,hy'⟩) (div_nonneg hx hy.le)
    ((div_le_one hy).mpr hxy)
  rwa [div_mul_cancel₀ _ hy.ne'] at h

/-- For the negative argument, use the two chords from zero to the positive
argument. Arcsine is not convex across the entire signed interval. -/
lemma arc_signed_half {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 1) (hs : 0 ≤ x+y) :
    2*arcsin ((x+y)/2) ≤ arcsin x + arcsin y := by
  have hy₀ : 0 ≤ y := by linarith
  rcases hy₀.eq_or_lt with h|h
  · have hx₀ : x = 0 := by linarith
    rw [hx₀,← h]
    norm_num
  have h₁ := arc_fraction (neg_nonneg.mpr hx) (by linarith : -x ≤ y) h hy
  have h₂ := arc_fraction (by linarith : 0 ≤ (x+y)/2) (by linarith) h hy
  have h₃ : -x/y*arcsin y + 2*((x+y)/2/y*arcsin y) = arcsin y := by field_simp; ring
  rw [arcsin_neg] at h₁
  linarith only [h₁,h₂,h₃]

lemma arc_signed_mid {x y : ℝ} (hx : x ≤ 1) (hy : y ≤ 1) (hs : 0 ≤ x+y) :
    2*arcsin ((x+y)/2) ≤ arcsin x + arcsin y := by
  rcases le_total x 0 with h₁|h₁
  · exact arc_signed_half h₁ hy hs
  rcases le_total y 0 with h₂|h₂
  · rw [add_comm x y,add_comm (arcsin x) (arcsin y)]
    exact arc_signed_half h₂ hx (by linarith)
  have h := arc_mix (show x ∈ Set.Icc (0:ℝ) 1 from ⟨h₁,hx⟩)
    (show y ∈ Set.Icc (0:ℝ) 1 from ⟨h₂,hy⟩) (a := 1/2) (b := 1/2) (by norm_num)
    (by norm_num) (by norm_num)
  rw [show 1/2*x+1/2*y = (x+y)/2 by ring] at h
  linarith only [h]

/-- Carry the entire linear gap into the arcsine sum. The two applications
of the signed midpoint inequality concern different pairs. -/
theorem arc_triple_gap {x y b c s : ℝ} (hx : x < 1) (hb : b < 1) (hc : c < 1)
    (hy : 0 ≤ y) (hxy : 0 ≤ x+y) (hbc : 2*y ≤ b+c) (hs : 0 ≤ s) (hg : 3*s ≤ x+2*y) :
    x+2*y-3*s ≤ arcsin x + arcsin b + arcsin c - 3*arcsin s := by
  have hy' : y < 1 := by linarith
  have h₁ := arc_signed_mid hb.le hc.le (by linarith)
  have h₂ := arcsin_le_arcsin (show y ≤ (b+c)/2 by linarith)
  have h₃ := arc_signed_mid hx.le hy'.le hxy
  have h₄ := arc_mix (show (x+y)/2 ∈ Set.Icc (0:ℝ) 1 from ⟨by linarith,by linarith⟩)
    (show y ∈ Set.Icc (0:ℝ) 1 from ⟨hy,hy'.le⟩) (a := 2/3) (b := 1/3) (by norm_num)
    (by norm_num) (by norm_num)
  rw [show 2/3*((x+y)/2)+1/3*y = (x+2*y)/3 by ring] at h₄
  have h₅ := arc_strong hs (show s ≤ (x+2*y)/3 by linarith) (by linarith)
  linarith only [h₁,h₂,h₃,h₄,h₅]

end PachSelection.Orthant
