module

public import Mathlib

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Star
open Real

/-- Dimension-free upper envelope from the two restrictions on `s` when
`6.16*s ≤ M`. A checker may prove either comparison independently. -/
def capA (M : ℝ) := 6/6.16-1.6*min M 0.2464/6.16^2
def capB (M : ℝ) := (6*0.04-1.6*0.04^2)/M

def lossBound (M k : ℝ) := 1+M^2/6+3*M^4/40-0.017*(π-2*arcsin M)*M^2*k^3

variable {M s k p p₀ r : ℝ}

lemma cap_envelope (hs : 0 < s) (hu : s ≤ 0.04) (hm : 6.16*s ≤ M) :
    (6*s-1.6*s^2)/M ≤ capA M ∧ (6*s-1.6*s^2)/M ≤ capB M := by
  have hp : 0 < M := lt_of_lt_of_le (by positivity) hm
  have h₁ : 6*s-1.6*s^2 ≤ 6*0.04-1.6*0.04^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 6-1.6*(0.04+s) by linarith only [hu])]
  refine ⟨?_,div_le_div_of_nonneg_right h₁ hp.le⟩
  apply (div_le_iff₀ hp).mpr
  unfold capA
  rcases le_total M 0.2464 with h|h
  · rw [min_eq_left h]
    have hh : 0 ≤ 6*6.16-1.6*(M+6.16*s) := by linarith only [h,hu]
    have hi := mul_nonneg (sub_nonneg.mpr hm) hh
    apply sub_nonneg.mp
    rw [show (6/6.16-1.6*M/6.16^2)*M-(6*s-1.6*s^2) =
      (M-6.16*s)*(6*6.16-1.6*(M+6.16*s))/6.16^2 by norm_num; ring]
    exact div_nonneg hi (sq_nonneg _)
  rw [min_eq_right h]
  linarith only [h,h₁]

lemma arc_lower (hm : 0 ≤ M) (hu : M ≤ 1) : M+M^3/6+3*M^5/40 ≤ arcsin M := by
  let f := fun t : ℝ => arcsin t-(t+t^3/6+3*t^5/40)
  let g := fun t : ℝ => 1/√(1-t^2)-(1+t^2/2+3*t^4/8)
  have hd (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) : HasDerivAt f (g t) t := by
    have h := hasDerivAt_id' t
    convert (hasDerivAt_arcsin (by linarith only [ht.1] : t ≠ -1) ht.2.ne).sub
      ((h.add ((h.pow 3).div_const 6)).add (((h.pow 5).const_mul 3).div_const 40)) using 1
    unfold g; ring
  have hp (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) : 0 ≤ g t := by
    have ht' : 0 < 1-t^2 := by nlinarith only [ht.1,ht.2]
    have he : ((1+t^2/2+3*t^4/8)*√(1-t^2))^2 ≤ 1 := by
      rw [mul_pow,Real.sq_sqrt ht'.le]
      linarith only [show 0 ≤ 40*t^6+15*t^8+9*t^10 by positivity]
    exact sub_nonneg.mpr ((le_div_iff₀ (Real.sqrt_pos.mpr ht')).mpr (by nlinarith only [he]))
  have h : MonotoneOn f (Set.Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Icc _ _) (by unfold f; fun_prop)
    · rw [interior_Icc]; exact fun t ht => (hd t ht).hasDerivWithinAt
    rw [interior_Icc]; exact hp
  have hh := h (Set.left_mem_Icc.mpr zero_le_one) ⟨hm,hu⟩ hm
  have h₀ : f 0 = 0 := by norm_num [f]
  exact sub_nonneg.mp (h₀.symm.trans_le hh)

lemma star_delta (hm : 0 < M) (hr : r = 1/8-arcsin M/(4*π))
    (hc : p ≤ (1/2+0.017*(M*k)^3)*r) (hu : M ≤ 1) :
    lossBound M k ≤ (8*π*(1/16-p))/M := by
  apply (le_div_iff₀ hm).mpr
  have hp := mul_le_mul_of_nonneg_left hc (show 0 ≤ 8*π by positivity)
  have he : 8*π*((1/2+0.017*(M*k)^3)*r) =
      (1/2+0.017*(M*k)^3)*(π-2*arcsin M) := by rw [hr]; field_simp; ring
  rw [he] at hp
  unfold lossBound
  linarith only [arc_lower hm.le hu,hp]

/-- The mesh test is a disjunction, so no division by the left endpoint
of the first `M`-cell is necessary. -/
theorem threshold (hs : 0 < s) (hu : s ≤ 0.04) (hM : M ≤ 1) (hn : p₀ ≤ p)
    (hreg : 8*π*(1/16-p₀) ≤ 6*s-1.6*s^2)
    (hstar : 6.16*s ≤ M → ∃ k r : ℝ, r = 1/8-arcsin M/(4*π) ∧
      p ≤ (1/2+0.017*(M*k)^3)*r ∧
      (capA M < lossBound M k ∨ capB M < lossBound M k)) : M < 6.16*s := by
  by_contra! hm
  have hp : 0 < M := lt_of_lt_of_le (by positivity) hm
  obtain ⟨k,r,hr,hc,h⟩ := hstar hm
  have h₁ := star_delta hp hr hc hM
  have h₂ := (mul_le_mul_of_nonneg_left (sub_le_sub_left hn (1/16)) (show 0 ≤ 8*π by positivity)).trans hreg
  have h₃ := h₁.trans (div_le_div_of_nonneg_right h₂ hp.le)
  obtain ⟨hA,hB⟩ := cap_envelope hs hu hm
  exact h.elim (fun h' => h'.not_ge (h₃.trans hA)) (fun h' => h'.not_ge (h₃.trans hB))

end PachSelection.Orthant.Star
