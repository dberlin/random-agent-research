module

public import PachUpperBall
public import PachConstant

@[expose] public section

namespace PachSelection

open Matrix Finset Module

variable {k : ℕ}

/-- Drop the zeroth functional and use the remaining dual basis as coordinates. -/
private theorem upper_coordinates (hk : 0 < k) (a : Fin (k+1) → PachPoint k →ₗ[ℝ] ℝ)
    (hli : LinearIndependent ℝ (fun j : {j : Fin (k+1) // j ≠ 0} => a j.val)) :
    ∃ e : PachPoint k ≃ₗ[ℝ] (Fin k → ℝ), ∀ y j, e y j = a j.succ y := by
  let : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  have h : LinearIndependent ℝ (fun j : Fin k => a j.succ) :=
    hli.comp (fun j : Fin k => ⟨j.succ, j.succ_ne_zero⟩)
      (fun _ _ he => Fin.succ_injective k (congrArg Subtype.val he))
  have hc : Fintype.card (Fin k) = finrank ℝ (Dual ℝ (PachPoint k)) := by
    rw [Subspace.dual_finrank_eq]
    simp [PachPoint]
  let b : Basis (Fin k) ℝ (Dual ℝ (PachPoint k)) :=
    basisOfLinearIndependentOfCardEqFinrank h hc
  refine ⟨(evalEquiv ℝ (PachPoint k)).trans b.dualBasis.equivFun, ?_⟩
  intro y j
  rw [LinearEquiv.trans_apply, Basis.dualBasis_equivFun, evalEquiv_apply, Dual.eval_apply]
  simp [b]

/-- Pull back the coordinate simplex. Its cone at each vertex consists of all
vectors on which the other functionals are nonnegative. -/
theorem upper_cone_basis (hk : 0 < k) (a : Fin (k+1) → PachPoint k →ₗ[ℝ] ℝ)
    (hsum : ∑ i, a i = 0)
    (hli : ∀ i : Fin (k+1), LinearIndependent ℝ (fun j : {j : Fin (k+1) // j ≠ i} => a j.val)) :
    ∃ x : Fin (k+1) → PachPoint k, (ballAugment x).det ≠ 0 ∧
      ∀ (i : Fin (k+1)) (p z : PachPoint k), (∀ j, j ≠ i → a j p ≤ a j z) →
      ∃ t : Fin (k+1) → ℝ, (∀ j, 0 ≤ t j) ∧ z = p + ∑ j, t j • (x j - x i) := by
  obtain ⟨e, he⟩ := upper_coordinates hk a (hli 0)
  let x (i : Fin (k+1)) := e.symm (fun j => if i = j.succ then 1 else 0)
  have coord (w : Fin (k+1) → ℝ) (j : Fin k) :
      e (∑ i, w i • x i) j = w j.succ := by
    simp [map_sum, x, mul_ite]
  refine ⟨x, ?_, ?_⟩
  · intro hd
    obtain ⟨w, hw, h⟩ := exists_vecMul_eq_zero_iff.mpr hd
    rw [vecMul_eq_sum] at h
    have hzero : ∑ i, w i = 0 := by
      simpa using congrFun h 0
    have hvec : ∑ i, w i • x i = 0 := by
      ext j
      simpa [WithLp.ofLp_sum] using congrFun h j.succ
    have hs (j : Fin k) : w j.succ = 0 := by
      rw [← coord w j, hvec, map_zero, Pi.zero_apply]
    apply hw
    funext i
    cases i using Fin.cases with
    | zero => simpa [Fin.sum_univ_succ, hs] using hzero
    | succ j => exact hs j
  · intro i p z hz
    let w (j : Fin (k+1)) := a j (z - p)
    have hw : ∑ j, w j = 0 := by
      unfold w
      rw [← LinearMap.sum_apply, hsum, LinearMap.zero_apply]
    have hvec : ∑ j, w j • x j = z - p := by
      apply e.injective
      funext j
      rw [coord, he]
    refine ⟨fun j => if j = i then 0 else w j, ?_, ?_⟩
    · intro j
      by_cases hj : j = i
      · simp [hj]
      · simp [hj, w, hz j hj]
    · have hterm (j : Fin (k+1)) : (if j = i then 0 else w j) • (x j - x i) =
          w j • x j - w j • x i := by
        by_cases hj : j = i <;> simp [hj, smul_sub]
      simp only [hterm, sum_sub_distrib, ← sum_smul, hw, zero_smul, sub_zero, hvec,
        add_sub_cancel]

end PachSelection
