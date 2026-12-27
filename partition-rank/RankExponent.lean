module

public import RankCoins
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section
noncomputable section
namespace PartitionRank.Detect
open Finset Real

private theorem weighted (q d : ℕ) (A : ℝ) (ha : 0 < A) :
    ((q+d).choose d : ℝ) ≤ A^q * (1 + 1/A)^(q+d) := by
  have h : A^d * ((q+d).choose d : ℝ) ≤ (A+1)^(q+d) := by
    rw [add_pow]
    have mem : d ∈ range (q+d+1) := mem_range.mpr (by omega)
    simpa only [one_pow,mul_one] using single_le_sum
      (f := fun i => A^i * (1:ℝ)^(q+d-i) * ((q+d).choose i : ℝ))
      (fun i _ => by positivity) mem
  apply le_of_mul_le_mul_left _ (pow_pos ha d)
  rw [← mul_assoc,← pow_add,add_comm d q,← mul_pow]
  rw [show A * (1 + 1 / A) = A + 1 by field_simp]
  exact h

theorem mark_price {q d D N : ℕ} (hq : q ≤ N) (hd : d ≤ 4096*(D+1)*N*D) :
    ((q+d).choose d : ℝ) ≤ exp ((13 + 2*(D:ℝ))*N) := by
  let A : ℝ := 4096 * (D+1 : ℝ)^2
  have ha : 0 < A := by unfold A; positivity
  have ha' : A ≤ exp (12 + 2*(D:ℝ)) := by
    have h2 : (2:ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
    have h12 : (4096:ℝ) ≤ exp 12 := by
      have e := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h2 12
      rw [← Real.exp_nat_mul] at e
      norm_num at e
      exact e
    unfold A
    rw [exp_add,show 2*(D:ℝ) = D+D by ring,exp_add,← sq]
    exact mul_le_mul h12 (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp D) 2)
      (by positivity) (Real.exp_pos _).le
  have hqd : ((q+d : ℕ) : ℝ) ≤ A*N := by
    have h : q+d ≤ 4096*(D+1)^2*N := by
      have e : 1 + 4096*(D+1)*D ≤ 4096*(D+1)^2 := by nlinarith
      have m := Nat.mul_le_mul_right N e
      rw [add_mul,one_mul,mul_assoc _ D N,mul_comm D N,← mul_assoc] at m
      exact (Nat.add_le_add hq hd).trans m
    unfold A
    exact_mod_cast h
  calc
    _ ≤ A^q * (1 + 1/A)^(q+d) := weighted q d A ha
    _ ≤ exp (12 + 2*(D:ℝ))^q * exp (1/A)^(q+d) := by
      apply mul_le_mul (pow_le_pow_left₀ ha.le ha' _)
      · exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1/A)]) _
      · positivity
      · positivity
    _ ≤ _ := by
      rw [← exp_nat_mul,← exp_nat_mul,← exp_add,Real.exp_le_exp]
      have h₁ := mul_le_mul_of_nonneg_right (show (q:ℝ) ≤ N by exact_mod_cast hq)
        (show (0:ℝ) ≤ 12+2*D by positivity)
      have h₂ : ((q+d : ℕ) : ℝ) * (1/A) ≤ N := by
        rw [← mul_div_assoc,mul_one,div_le_iff₀ ha,mul_comm]
        exact hqd
      linarith

end PartitionRank.Detect
end
