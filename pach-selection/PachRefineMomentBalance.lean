module

public import PachRefineData

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Matrix Real Finset
variable {d : ℕ}

structure Deficient (D : Mat d) (c : ℝ) : Prop where
  nn : ∀ i j, 0 ≤ D i j
  row : ∀ i, ∑ j, D i j ≤ 1
  col : ∀ j, ∑ i, D i j ≤ 1
  total : (d:ℝ) - ∑ i, ∑ j, D i j ≤ 1-c

lemma Deficient.balance {D : Mat d} {c : ℝ} (h : Deficient D c) :
    ∃ B ∈ doublyStochastic ℝ (Fin d), ∀ i j, D i j ≤ B i j := by
  let r (i) := 1-∑ j, D i j
  let t (j) := 1-∑ i, D i j
  let e := ∑ i, r i
  have row (i) : 0 ≤ r i := sub_nonneg.mpr (h.row _)
  have col (j) : 0 ≤ t j := sub_nonneg.mpr (h.col _)
  have eq : ∑ j, t j = e := by
    unfold t e r
    rw [sum_sub_distrib,sum_sub_distrib,sum_comm (f := fun j i => D i j)]
  have en : 0 ≤ e := sum_nonneg fun i _ => row i
  have paid (i j) := mul_nonneg (inv_nonneg.mpr en) (mul_nonneg (row i) (col j))
  refine ⟨Matrix.of fun i j => D i j+e⁻¹*(r i*t j),?_,?_⟩
  · refine mem_doublyStochastic_iff_sum.mpr ⟨fun i j => add_nonneg (h.nn i j) (paid i j),?_,?_⟩
    · intro i
      simp only [Matrix.of_apply,sum_add_distrib,← Finset.mul_sum,eq]
      by_cases zero : e = 0
      · have low : r i ≤ e := single_le_sum (fun a _ => row a) (mem_univ i)
        have hz := le_antisymm (low.trans_eq zero) (row i)
        rw [zero,mul_zero,mul_zero,add_zero]
        exact (sub_eq_zero.mp hz).symm
      rw [mul_left_comm,inv_mul_cancel₀ zero,mul_one]
      exact add_sub_cancel _ _
    intro j
    simp only [Matrix.of_apply,sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]
    change (∑ i, D i j)+e⁻¹*(e*t j) = 1
    by_cases zero : e = 0
    · have low : t j ≤ e := (single_le_sum (fun a _ => col a) (mem_univ j)).trans_eq eq
      have hz := le_antisymm (low.trans_eq zero) (col j)
      rw [zero,zero_mul,mul_zero,add_zero]
      exact (sub_eq_zero.mp hz).symm
    rw [← mul_assoc,inv_mul_cancel₀ zero,one_mul]
    exact add_sub_cancel _ _
  intro i j
  exact le_add_of_nonneg_right (paid i j)

lemma permutation_sum {B : Mat d} {w : Equiv.Perm (Fin d) → ℝ}
    (eq : ∑ σ, w σ • σ.permMatrix ℝ = B) (i : Fin d) (f : Vec d) :
    ∑ σ, w σ*f (σ i) = ∑ j, B i j*f j := by
  rw [← eq]
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_mul]
  rw [sum_comm (s := (univ : Finset (Fin d)))]
  refine sum_congr rfl fun σ _ => ?_
  simp [Equiv.Perm.permMatrix,Equiv.toPEquiv_apply,ite_mul]

end PachSelection.Refine
