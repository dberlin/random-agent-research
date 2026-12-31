module

public import PachArcsineBounds

@[expose] public section
noncomputable section
namespace PachSelection.Orthant
open Real Finset

lemma arc_convex : ConvexOn ℝ (Set.Icc 0 1) arcsin := by
  apply MonotoneOn.convexOn_of_deriv (convex_Icc _ _) continuous_arcsin.continuousOn
  · rw [interior_Icc]
    intro x hx
    exact (hasDerivAt_arcsin (by linarith [hx.1]) hx.2.ne).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx y hy hxy
    rw [(hasDerivAt_arcsin (x := x) (by linarith [hx.1]) hx.2.ne).deriv,
      (hasDerivAt_arcsin (x := y) (by linarith [hy.1]) hy.2.ne).deriv]
    exact one_div_le_one_div_of_le (sqrt_pos.mpr (by nlinarith [hy.1,hy.2]))
      (sqrt_le_sqrt (sub_le_sub_left (pow_le_pow_left₀ hx.1.le hxy 2) _))

lemma arc_mix {x y a b : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b ≤ 1) :
    arcsin (a*x + b*y) ≤ a*arcsin x + b*arcsin y := by
  let w : Fin 3 → ℝ := ![a,b,1-(a+b)]
  let v : Fin 3 → ℝ := ![x,y,0]
  have hw (i : Fin 3) (_ : i ∈ univ) : 0 ≤ w i := by
    fin_cases i
    · exact ha
    · exact hb
    · exact sub_nonneg.mpr hs
  have hv (i : Fin 3) (_ : i ∈ univ) : v i ∈ Set.Icc (0:ℝ) 1 := by
    fin_cases i
    · exact hx
    · exact hy
    · exact ⟨le_rfl,zero_le_one⟩
  have hsum : ∑ i, w i = 1 := by simp [Fin.sum_univ_succ, w]; ring
  simpa [Fin.sum_univ_succ,w,v] using arc_convex.map_sum_le hw hsum hv

lemma arc_scale {x a : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    arcsin (a*x) ≤ a*arcsin x := by
  simpa using arc_mix hx (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 by simp) ha le_rfl (by simpa)

lemma arc_linear {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 0.8) : arcsin x ≤ 1.3*x := by
  have h₁ : (0.82:ℝ) ≤ sin (π/3) := by
    rw [sin_pi_div_three,le_div_iff₀ (by norm_num)]
    exact le_sqrt_of_sq_le (by norm_num)
  have h₂ := arcsin_le_arcsin h₁
  rw [arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])] at h₂
  have he := arc_mix (show (0.82:ℝ) ∈ Set.Icc (0:ℝ) 1 by constructor <;> norm_num)
    (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 by simp) (a := 100*x/82) (b := 0)
    (by positivity) le_rfl (by linarith)
  rw [show 100*x/82*0.82 + 0*0 = x by ring,zero_mul,add_zero] at he
  linarith only [he,hx,mul_le_mul_of_nonneg_left h₂ hx,mul_le_mul_of_nonneg_left pi_lt_d2.le hx]

lemma arc_strong {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1) :
    arcsin x ≤ arcsin y - (y-x) := by
  have h : arcsin x - x ≤ arcsin y - y := by
    apply endpoint_comparison (f := fun t => arcsin t - t) hxy
    intro t ht
    have ht₀ := hx.trans ht.1
    have ht₁ := ht.2.trans_lt hy
    refine ⟨_,?_, (hasDerivAt_arcsin (x := t) (by linarith) ht₁.ne).sub (hasDerivAt_id' t)⟩
    linarith only [reciprocal_sqrt_lower (sq_nonneg t) (by nlinarith),sq_nonneg t]
  linarith only [h]

end PachSelection.Orthant
