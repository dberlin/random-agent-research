module

public import PachTripleTheorem

@[expose] public section
noncomputable section
namespace PachSelection.Orthant
open Real

lemma arc_strict_convex : StrictConvexOn ℝ (Set.Icc 0 1) arcsin := by
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Icc _ _) continuous_arcsin.continuousOn
  rw [interior_Icc]
  intro x hx y hy hxy
  rw [(hasDerivAt_arcsin (x := x) (by linarith [hx.1]) hx.2.ne).deriv,
    (hasDerivAt_arcsin (x := y) (by linarith [hy.1]) hy.2.ne).deriv]
  have h₀ : 0 < 1-y^2 := by nlinarith [hy.1,hy.2]
  exact one_div_lt_one_div_of_lt (sqrt_pos.mpr h₀)
    (sqrt_lt_sqrt h₀.le (by linarith only [mul_pos (sub_pos.mpr hxy) (add_pos hy.1 hx.1)]))

lemma tetra_arc {x y b c r : ℝ} (hx : -1 < x) (hx' : x < 1) (hb : b < 1) (hc : c < 1)
    (hr : 1/2 ≤ r) (hr' : r < 1) (hs : r = 1/2 → 1/3 < x)
    (hy : (1-r)*(2*y) = r*(1-x)) (hbc : 2*y ≤ b+c) :
    3*arcsin (1/3) < arcsin x+arcsin b+arcsin c := by
  have h₁ : 1 ≤ x+2*y := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hr')
    linarith only [hy,mul_nonneg (show 0 ≤ 2*r-1 by linarith) (sub_nonneg.mpr hx'.le)]
  have hy₀ : 0 ≤ y := by linarith
  rcases hr.eq_or_lt with h|h
  · have hx₁ := hs h.symm
    have he : x+2*y = 1 := by rw [← h] at hy; linarith
    have h₂ := arc_strict_convex.2 (show x ∈ Set.Icc (0:ℝ) 1 from ⟨by linarith,hx'.le⟩)
      (show y ∈ Set.Icc (0:ℝ) 1 from ⟨hy₀,by linarith only [hx,he]⟩) (by linarith)
      (by norm_num : (0:ℝ) < 1/3) (by norm_num : (0:ℝ) < 2/3) (by norm_num)
    simp only [smul_eq_mul] at h₂
    rw [show 1/3*x+2/3*y = 1/3 by linarith] at h₂
    linarith only [h₂,arc_signed_mid hb.le hc.le (by linarith),arcsin_le_arcsin
      (show y ≤ (b+c)/2 by linarith)]
  · have hg : 1 < x+2*y := by
      apply lt_of_mul_lt_mul_left _ (sub_pos.mpr hr').le
      linarith only [hy,mul_pos (show 0 < 2*r-1 by linarith) (sub_pos.mpr hx')]
    have h₂ := arc_triple_gap hx' hb hc hy₀ (by linarith) hbc (by norm_num : (0:ℝ) ≤ 1/3) (by linarith)
    linarith only [h₂,hg]

end PachSelection.Orthant

namespace PachSelection.FacetWeights
open Finset Real Orthant
local notation "ι" => Fin (2+2)

/-- In a tetrahedron the parameter `(N-4)/N` vanishes. A heavy pair
instead gives strictness unless all four weights agree. -/
lemma tetra_pair (F : FacetWeights 2) (hn : ∃ i j, i ≠ j ∧ F.x i j ≠ s 2) :
    ∃ i j, i ≠ j ∧ 1/2 ≤ F.w i+F.w j ∧ (F.w i+F.w j = 1/2 → 1/3 < F.x i j) := by
  rcases F.U_nonneg.eq_or_lt with hu|hu
  · obtain ⟨i,j,hij,hx⟩ := F.positive_edge hu.symm hn
    refine ⟨i,j,hij,?_,fun _ => ?_⟩
    · norm_num [F.uniform_of_U_zero hu.symm]
    · rw [H,ite_eq_right hij] at hx
      norm_num [s] at hx
      linarith
  · obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' univ_nonempty F.y
    have h : 0 < F.y i := hu.trans_eq hi
    have hi' : 1/4 < F.w i := by
      norm_num [y,s] at h
      linarith
    have he : ∃ j, j ≠ i ∧ 1/2 < F.w i+F.w j := by
      by_contra! hn'
      have hsum := sum_le_sum (s := univ.erase i) (f := F.w) (g := fun _ => 1/2-F.w i)
        (fun j hj => by linarith [hn' j (ne_of_mem_erase hj)])
      rw [erase_sum,F.mass,sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ i),card_univ,
        Fintype.card_fin] at hsum
      norm_num at hsum
      linarith
    obtain ⟨j,hj,hgt⟩ := he
    exact ⟨i,j,hj.symm,hgt.le,fun h => (hgt.ne' h).elim⟩

end PachSelection.FacetWeights
