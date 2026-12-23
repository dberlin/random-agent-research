import Strong
import FlatGeometry

namespace AffineCoverRank.Flats
open Finset

variable {d : ℕ}

private lemma sparse_inversion (T : Cube d → ℝ) (x : Cube d) :
    T x = ∑ u ∈ wsupp T, (2 ^ d : ℝ)⁻¹ * walsh T u * chi u x := by
  calc
    T x = (2 ^ d : ℝ)⁻¹ * ∑ u, walsh T u * chi u x := by
      rw [walsh_inversion]; field_simp
    _ = (2 ^ d : ℝ)⁻¹ * ∑ u ∈ wsupp T, walsh T u * chi u x := by
      congr 1
      symm
      refine sum_subset (subset_univ _) fun u _ hu => ?_
      simp [wsupp] at hu
      rw [hu, zero_mul]
    _ = _ := by simp only [mul_sum, mul_assoc]

/-- Retract onto `z + Wᗮ`, paying one error bound per nonzero Walsh coefficient of the test. -/
theorem projected_tests (h : Cube d → ℝ) (W : Space d) (z : Cube d) (E : ℕ)
    (err : ∀ v ∈ W, sp (h * (1 - sch v (dot v z))) ≤ E) :
    ∃ P : Cube d →ₗ[ZMod 2] Cube d, LinearMap.range P = perp W ∧
      (∀ x ∈ perp W, P x = x) ∧ ∀ T : Cube d → ℝ,
        sp (h * (fun x => T (P (x + z) + z))) ≤ sp (h * T) + sp T * E := by
  obtain ⟨B, hb⟩ := (perp W).subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (perp W).subtype_injective)
  let P := (perp W).subtype.comp B
  have fixed (x : Cube d) (hx : x ∈ perp W) : P x = x := by
    change (perp W).subtype ((B.comp (perp W).subtype) ⟨x, hx⟩) = x
    rw [hb]; rfl
  refine ⟨P, le_antisymm ?_ ?_, fixed, fun T => ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact (B x).property
  · exact fun x hx => ⟨x, fixed x hx⟩
  let v := fun u => u + tr P u
  have hv (u : Cube d) : v u ∈ W := by
    rw [← perp_perp W]
    apply mem_perp.mpr
    intro x hx
    rw [show v u = u + tr P u from rfl, dot_add_left, dot_tr, fixed x hx,
      CharTwo.add_self_eq_zero]
  have hchi (u x : Cube d) : chi u (P (x + z) + z) = chi u x * sch (v u) (dot (v u) z) x := by
    unfold chi sch
    rw [← sgn_add, ← dot_add_right, show v u = u + tr P u from rfl, dot_add_left, dot_tr,
      dot_add_right u x z, ← add_assoc, ← add_assoc, CharTwo.add_self_eq_zero, zero_add,
      dot_add_right, add_comm]
  let D := fun u => sch u 0 * (h * (1 - sch (v u) (dot (v u) z)))
  have hd (u : Cube d) : sp (D u) ≤ E := (sp_sch_mul _ _ _).trans (err _ (hv u))
  have expansion : h * (fun x => T (P (x + z) + z)) = h * T +
      ∑ u ∈ wsupp T, fun x => -((2 ^ d : ℝ)⁻¹ * walsh T u) * D u x := by
    rw [add_comm, ← sub_eq_iff_eq_add]
    funext x
    simp only [Pi.sub_apply, Pi.mul_apply, Finset.sum_apply]
    rw [sparse_inversion T (P (x + z) + z), sparse_inversion T x, mul_sum, mul_sum,
      ← sum_sub_distrib]
    refine sum_congr rfl fun u _ => ?_
    simp only [hchi, D, Pi.mul_apply, Pi.sub_apply, Pi.one_apply,
      show sch u 0 x = chi u x by simp [sch, chi]]
    ring
  rw [expansion]
  refine (sp_add_le _ _).trans (Nat.add_le_add_left ?_ _)
  calc
    _ ≤ ∑ _u ∈ wsupp T, E := (sp_sum_le _ _).trans (sum_le_sum fun u _ =>
      (sp_const_mul_le _ (D u)).trans (hd u))
    _ = sp T * E := by rw [sum_const, smul_eq_mul, sp]

end AffineCoverRank.Flats
