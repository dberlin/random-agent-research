module

public import PachDualFrame

@[expose] public section
noncomputable section
namespace PachSelection.Spherical.Tetra
open Real Finset Orthant
variable {u : Frame} {i j k l : Index}

lemma unit_triple_bound (hu : IsUnitFrame u) (h : Essential u) (hij : i ≠ j)
    (hki : k ≠ i) (hkj : k ≠ j) :
    (gram u j k-gram u i j*gram u i k)^2 < (1-gram u i j^2)*(1-gram u i k^2) := by
  have hc := conditional_diag h hij hki hkj
  have hp := pair_positive h hij
  rw [conditional,correction,hu,hu,hu,gram_symmetric u k i,gram_symmetric u k j,
    sub_pos,div_lt_iff₀ hp] at hc
  unfold pairDet at hc
  rw [hu,hu] at hc
  linarith only [hc]

lemma strict_triangle_aux {x y z : ℝ} (hx : -1 ≤ x ∧ x ≤ 1) (hy : -1 ≤ y ∧ y ≤ 1)
    (hz : -1 ≤ z ∧ z ≤ 1) (h : (y-x*z)^2 < (1-x^2)*(1-z^2)) :
    arccos y < arccos x + arccos z := by
  by_cases hs : arccos x+arccos z ≤ π
  · have hx' : 0 ≤ 1-x^2 := by nlinarith [hx.1,hx.2]
    have h₁ := (sqrt_lt_sqrt (sq_nonneg _) h)
    rw [sqrt_sq_eq_abs,sqrt_mul hx'] at h₁
    apply (strictAntiOn_cos.lt_iff_gt ⟨add_nonneg (arccos_nonneg x) (arccos_nonneg z),hs⟩
      ⟨arccos_nonneg y,arccos_le_pi y⟩).mp
    rw [cos_arccos hy.1 hy.2,cos_add,cos_arccos hx.1 hx.2,cos_arccos hz.1 hz.2,
      sin_arccos,sin_arccos]
    linarith only [(abs_lt.mp h₁).1]
  · exact (arccos_le_pi y).trans_lt (lt_of_not_ge hs)

lemma strict_triangle (hu : IsUnitFrame u) (hi : LinearIndependent ℝ u) (hij : i ≠ j)
    (hki : k ≠ i) (hkj : k ≠ j) : edge u j k < edge u i j + edge u i k :=
  strict_triangle_aux (gram_bounds hu _ _) (gram_bounds hu _ _) (gram_bounds hu _ _)
    (unit_triple_bound hu ⟨independent_positive hi,strict_deletion hi⟩ hij hki hkj)

/-- Dual triangle inequalities, expressed using the complementary-pair
indexing of the primal lengths. -/
lemma dual_triangle (hi : LinearIndependent ℝ u) (p : Paired i j k l) :
    theta (gram u) i j < theta (gram u) k j + theta (gram u) l j := by
  have p₁ : Paired k j i l := ⟨p.kj,p.ki.symm,p.ij,p.kl.symm,p.lj,p.li.symm⟩
  have p₂ : Paired l j i k := ⟨p.lj,p.li.symm,p.ij,p.kl,p.kj,p.ki.symm⟩
  rw [theta_dual hi p,theta_dual hi p₁,theta_dual hi p₂,add_comm]
  exact strict_triangle (unitRows_diag (dual_independent hi)) (unitRows_independent (dual_independent hi))
    p.ki.symm p.li p.kl.symm

end PachSelection.Spherical.Tetra
