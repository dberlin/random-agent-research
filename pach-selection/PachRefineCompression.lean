module

public import PachRefineMetricStep
public import PachGramVolume

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Matrix Module Finset Real WithLp
open scoped InnerProductSpace
variable {d : ℕ}

lemma gram_change {J : Type*} [Fintype J] [DecidableEq J] (v : J → Space d) (A : Matrix J J ℝ) :
    (Matrix.gram ℝ (fun i => ∑ k, A k i • v k)).det = A.det^2 * (Matrix.gram ℝ v).det := by
  have eq : Matrix.gram ℝ (fun i => ∑ k, A k i • v k) = Aᵀ * (Matrix.gram ℝ v * A) := by
    ext i j
    rw [Matrix.gram_apply,Matrix.mul_apply,sum_inner]
    refine sum_congr rfl fun k _ => ?_
    rw [real_inner_smul_left,inner_sum,Matrix.transpose_apply,Matrix.mul_apply]
    exact congrArg (A k i * ·) (sum_congr rfl fun l _ => by
      rw [real_inner_smul_right,Matrix.gram_apply,mul_comm])
  rw [eq,det_mul,det_transpose,det_mul]
  ring

lemma span_dim (Y : Fin d → Space d) (S : Finset (Fin d)) (pos : 0 < (gramOn Y S).det) :
    finrank ℝ (sp Y S) = S.card :=
  (finrank_span_eq_card (Matrix.linearIndependent_of_det_gram_ne_zero pos.ne')).trans (Fintype.card_coe S)

lemma compressed (Y : Fin d → Space d) (S : Finset (Fin d)) (P : Map d)
    (B : OrthonormalBasis S ℝ (sp Y S)) :
    jac P Y S = (gramOn Y S).det * (Matrix.gram ℝ (fun j => P (B j))).det := by
  let V := sp Y S
  let X : S → V := fun i => ⟨Y i,Submodule.subset_span (Set.mem_range_self i)⟩
  let A : Matrix S S ℝ := Matrix.of fun i j => B.repr (X j) i
  have sum (i : S) : (∑ j, A j i • (B j : Space d)) = Y i := by
    change (∑ j, A j i • V.subtype (B j)) = V.subtype (X i)
    simpa only [A,Matrix.of_apply,map_sum,map_smul] using congrArg V.subtype (B.sum_repr (X i))
  have old : (gramOn Y S).det = A.det^2 := by
    have h := gram_change (fun j => (B j : Space d)) A
    have orth : Matrix.gram ℝ (fun j => (B j : Space d)) = 1 := by
      ext i j
      rw [Matrix.gram_apply,Matrix.one_apply]
      exact orthonormal_iff_ite.mp B.orthonormal i j
    rw [orth,det_one,mul_one] at h
    simp_rw [sum] at h
    exact h
  have h := gram_change (fun j => P (B j)) A
  have eq (i : S) : (∑ j, A j i • P (B j)) = P (Y i) := by rw [← sum i,map_sum]; simp only [map_smul]
  simp_rw [eq] at h
  rw [old]
  exact h

end PachSelection.Refine
