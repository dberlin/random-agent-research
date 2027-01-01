module

public import PachRefineMomentBudget

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Real Finset Matrix
variable {d : ℕ} {γ x l : ℝ} {a ν : Vec d}

lemma middle_cost (gp : 0 < γ) (xp : 0 ≤ x) (nn : ∀ i, 0 ≤ ν i) (cap : ∀ i, γ*ν i ≤ a i)
    (base : -2*l*d*x-4*d ≤ ∑ i, log (min 1 (ν i+exp (-x)^2)))
    (L R : Finset (Fin d)) (lo : ∀ i ∈ L, a i < γ*exp (-1.5*x))
    (hi : ∀ i ∈ R, γ*exp (-1.5*x) ≤ a i) :
    R.card*log γ-2*l*d*x-6*d+1.5*L.card*x ≤ ∑ i ∈ R, log (min γ (a i)) := by
  let f i := log (min 1 (ν i+exp (-x)^2))
  have pos i : 0 < min 1 (ν i+exp (-x)^2) := lt_min zero_lt_one
    (add_pos_of_nonneg_of_pos (nn _) (by positivity))
  have loss (i) : f i ≤ 0 := log_nonpos (pos i).le (min_le_left _ _)
  have small : exp (-x)^2 ≤ exp (-1.5*x) := by
    rw [← exp_nat_mul,Nat.cast_ofNat]
    exact exp_le_exp.mpr (by linarith only [xp])
  have two := log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  have low (i) (mem : i ∈ L) : f i ≤ 1-1.5*x := by
    have lt := lt_of_mul_lt_mul_left ((cap i).trans_lt (lo i mem)) gp.le
    have h := log_le_log (pos i) ((min_le_right _ _).trans (add_le_add lt.le small))
    rw [← two_mul,log_mul (by norm_num) (exp_pos _).ne',log_exp] at h
    unfold f
    linarith only [h,two]
  have high (i) (mem : i ∈ R) : f i ≤ log (min γ (a i))-log γ+1 := by
    have hp := (mul_pos gp (exp_pos _)).trans_le (hi i mem)
    have le : γ*min 1 (ν i+exp (-x)^2) ≤ 2*min γ (a i) := by
      rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
      refine le_min ?_ ?_
      · exact (mul_le_of_le_one_right gp.le (min_le_left _ _)).trans (by linarith only [gp])
      refine (mul_le_mul_of_nonneg_left (min_le_right _ _) gp.le).trans ?_
      rw [mul_add,two_mul]
      exact add_le_add (cap i) ((mul_le_mul_of_nonneg_left small gp.le).trans (hi i mem))
    have h := log_le_log (mul_pos gp (pos i)) le
    rw [log_mul gp.ne' (pos i).ne',log_mul (by norm_num) (lt_min gp hp).ne'] at h
    unfold f
    linarith only [h,two]
  have dis : Disjoint L R := disjoint_left.mpr fun i il ir => (lo i il).not_ge (hi i ir)
  have all := sum_le_sum_of_subset_of_nonneg (f := fun i => -f i) (subset_univ (L ∪ R))
    (fun i _ _ => neg_nonneg.mpr (loss i))
  rw [sum_union dis,sum_neg_distrib,sum_neg_distrib,sum_neg_distrib] at all
  have first := sum_le_sum (s := L) low
  have last := sum_le_sum (s := R) high
  rw [sum_const,nsmul_eq_mul] at first
  rw [sum_add_distrib,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at last
  have size (S : Finset (Fin d)) : (S.card:ℝ) ≤ d := by exact_mod_cast (card_le_univ S).trans_eq (Fintype.card_fin _)
  change -2*l*d*x-4*d ≤ ∑ i, f i at base
  linarith only [base,all,first,last,size L,size R]

lemma meanDiag_cap {w z : Vec d} {H : Fin d → Mat d} {A : Mat d} (a : A.IsHermitian)
    (psd : ∀ i, (H i).PosSemidef) (gp : 0 < γ) (S : Finset (Fin d))
    (zp : ∀ i, 0 < z i) (le : ∀ i, w i ≤ z i)
    (dom : (A-γ • ∑ i, z i • H i).PosSemidef) (j : Fin d) :
    γ*meanDiag a H S w j ≤ sorted a j := by
  have aux : (A-∑ i, (γ*z i) • H i).PosSemidef := by
    simpa only [Finset.smul_sum,smul_smul] using dom
  refine le_trans ?_ (coords_cap a aux j)
  unfold meanDiag
  rw [Finset.mul_sum]
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (f := fun i => coords a H j i*(γ*z i))
    (subset_univ S) (fun i _ _ => mul_nonneg (coords_nn a psd j i) (mul_pos gp (zp i)).le))
  intro i _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le i) gp.le) (coords_nn a psd j i)

end PachSelection.Refine
