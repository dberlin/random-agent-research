module

public import PachArcConvex
public import PachDeficitBounds

@[expose] public section
noncomputable section
namespace PachSelection.Orthant
open Real

lemma arc_arm {x z y a b t : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 0.38) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : a+b ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 2)
    (hx : x ≤ a*((1-t)*z) + b*(y*z)) :
    arcsin x ≤ a*(arcsin z - t*z) + b*(2.6*z) := by
  have h₁ := mul_nonneg (sub_nonneg.mpr ht') hz
  have h₂ := mul_nonneg hy hz
  have h₃ : (1-t)*z ≤ z := mul_le_of_le_one_left hz (sub_le_self _ ht)
  have h₄ : y*z ≤ 2*z := mul_le_mul_of_nonneg_right hy' hz
  have hm := arc_mix (show (1-t)*z ∈ Set.Icc (0:ℝ) 1 from ⟨h₁,by linarith⟩)
    (show y*z ∈ Set.Icc (0:ℝ) 1 from ⟨h₂,by linarith⟩) ha hb hs
  refine (arcsin_le_arcsin hx).trans (hm.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ ha)
    (mul_le_mul_of_nonneg_left ?_ hb)))
  · linarith only [arc_strong h₁ h₃ (by linarith)]
  · linarith only [arc_linear h₂ (by linarith),h₄]

/-- The three possible vertices of the star triangle are absorbed by the
first vertex's bound. `μ` includes the inverse-square-root ratio, so only
`μ ≤ λ` is used for the two edges that have opposite signs. -/
theorem triangle_arc {z p θ L μ α β γ g E F x y v : ℝ}
    (hz : 0 ≤ z) (hz' : z ≤ 0.38) (hp : 1.72*z ≤ p) (hp' : p ≤ 0.663)
    (ht : 0 ≤ θ) (ht' : θ ≤ 0.216) (hL : L ≤ 1) (hμ : 0 ≤ μ) (hμ' : μ ≤ L)
    (ha : 0 ≤ α) (hb : 0 ≤ β) (hc : 0 ≤ γ) (hs : α+β+γ = 1)
    (hg : g = L*θ) (he : θ ≤ E) (he' : E ≤ 0.275) (hf : 0 ≤ F) (hf' : F ≤ 0.275)
    (hx : x ≤ α*((1-3*g)*z) + β*((1+3*g)*z))
    (hy : y ≤ α*((1-(2*E+F))*z) + γ*((1+E+2*F)*z)) (hv : -v ≤ α*p) :
    arcsin x + μ*(arcsin y-arcsin v) ≤ 2*arcsin z + arcsin p - 5*z*θ := by
  have hL₀ := hμ.trans hμ'
  have hg₀ : 0 ≤ g := hg.symm ▸ mul_nonneg hL₀ ht
  have hg₁ : g ≤ θ := by rw [hg]; exact mul_le_of_le_one_left ht hL
  have hx' := arc_arm hz hz' ha hb (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) hx
  have hy' := arc_arm hz hz' ha hc (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) hy
  have hp₀ : 0 ≤ p := by linarith
  have hv' := (arcsin_le_arcsin hv).trans (arc_scale (show p ∈ Set.Icc (0:ℝ) 1 from
    ⟨hp₀,by linarith⟩) ha (by linarith))
  rw [arcsin_neg] at hv'
  have hz₁ : z ≤ arcsin z := by linarith only [arcsin_cubic hz (by linarith),pow_nonneg hz 3]
  have hp₁ : p ≤ arcsin p := by linarith only [arcsin_cubic hp₀ (by linarith),pow_nonneg hp₀ 3]
  have ht₁ := mul_le_mul_of_nonneg_right ht' hz
  have hmid : 0 ≤ arcsin z + arcsin p - 5*θ*z := by linarith
  have hside : 2.6*z ≤ 2*arcsin z + arcsin p - 5*z*θ := by linarith
  have htwo : arcsin y - arcsin v ≤ α*(arcsin z+arcsin p-2*θ*z) + γ*(2.6*z) := by
    linarith only [hy',hv',mul_nonneg (mul_nonneg ha (show 0 ≤ 2*E+F-2*θ by linarith)) hz]
  have hscale : μ*(arcsin y-arcsin v) ≤ L*(α*(arcsin z+arcsin p-2*θ*z) + γ*(2.6*z)) := by
    refine (mul_le_mul_of_nonneg_left htwo hμ).trans (mul_le_mul_of_nonneg_right hμ' ?_)
    exact add_nonneg (mul_nonneg ha (by linarith)) (by positivity)
  rw [hg] at hx'
  have hcomb := congrArg (fun t => t*(2*arcsin z+arcsin p-5*z*θ)) hs
  linarith only [hcomb,hx',hscale,mul_nonneg (mul_nonneg ha (sub_nonneg.mpr hL)) hmid,
    mul_le_mul_of_nonneg_left hside (add_nonneg hb hc),
    mul_nonneg (mul_nonneg hc (sub_nonneg.mpr hL)) hz]

end PachSelection.Orthant
