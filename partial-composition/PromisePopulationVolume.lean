module

public import PromisePriceProjection
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section
noncomputable section
namespace PartialComposition.Population
open Finset Module
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Maximize absolute determinant on a product of unit balls. The identity
for one column replacement then gives all coordinate bounds simultaneously.
There is no full-rank assumption on the defining family of functions. -/
theorem volume_basis (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃ B : Basis (Fin (finrank ℝ E)) ℝ E, (∀ i, ‖B i‖ ≤ 1) ∧
      ∀ i (x : E), ‖B.coord i x‖ ≤ ‖x‖ := by
  let N := Fin (finrank ℝ E)
  let e : Basis N ℝ E := Module.finBasis ℝ E
  let S := Set.pi Set.univ (fun _ : N => Metric.closedBall (0:E) 1)
  have compact : IsCompact S := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have cont : Continuous (fun v : N → E => |e.det v|) := by
    simp only [Basis.det_apply]
    exact e.continuous_toMatrix.matrix_det.abs
  let c (i : N) := (1+‖e i‖)⁻¹
  have pos (i : N) : 0 < c i := by unfold c; positivity
  let y : N → E := fun i => c i • e i
  have small : y ∈ S := by
    intro i _
    rw [Metric.mem_closedBall,dist_zero_right]
    change ‖c i • e i‖ ≤ 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (pos i)]
    change (1+‖e i‖)⁻¹ * ‖e i‖ ≤ 1
    rw [← div_eq_inv_mul,div_le_iff₀ (by positivity),one_mul]
    exact le_add_of_nonneg_left zero_le_one
  have start : 0 < |e.det y| := by
    have d : e.det y = ∏ i, c i := by
      simpa only [RingHom.id_apply,smul_eq_mul,AlternatingMap.coe_multilinearMap,
        e.det_self,mul_one] using e.det.toMultilinearMap.map_smul_univ c e
    rw [d]
    exact abs_pos.mpr (prod_pos (fun i _ => pos i)).ne'
  obtain ⟨v,hv,top⟩ := compact.exists_isMaxOn ⟨y,small⟩ cont.continuousOn
  have det : 0 < |e.det v| := start.trans_le (top small)
  obtain ⟨li,sp⟩ := e.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr (abs_pos.mp det))
  let B : Basis N ℝ E := Basis.mk li sp.ge
  have unit (i) : ‖v i‖ ≤ 1 := by simpa using hv i (Set.mem_univ _)
  refine ⟨B,fun i => by simpa only [B,Basis.coe_mk] using unit i,?_⟩
  intro i x
  have control (z : E) (hz : ‖z‖ ≤ 1) : ‖B.coord i z‖ ≤ 1 := by
    have sub : Function.update v i z ∈ S := by
      intro j _
      by_cases hit : j = i
      · subst j; simpa using hz
      simpa only [Function.update_of_ne hit] using hv j (Set.mem_univ _)
    have h : |e.det (Function.update v i z)| ≤ |e.det v| := top sub
    have eq : e.det v * B.coord i z = e.det (Function.update v i z) :=
      DFunLike.congr_fun (e.det_smul_mk_coord_eq_det_update li sp.ge i) z
    rw [← eq,abs_mul] at h
    rw [Real.norm_eq_abs]
    exact (mul_le_mul_iff_right₀ det).mp (by rw [mul_one]; exact h)
  by_cases zero : x = 0
  · simp [zero]
  have xp := norm_pos_iff.mpr zero
  have h := control (‖x‖⁻¹ • x) (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr xp),inv_mul_cancel₀ xp.ne'])
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr xp),← div_eq_inv_mul,
    div_le_iff₀ xp,one_mul] at h
  exact h

end PartialComposition.Population
