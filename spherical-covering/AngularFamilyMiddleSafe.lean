module

public import AngularFamilyMiddleScan

/-! The entrywise absolute bound for both integer transforms follows from
Vandermonde's identity. Only the two denominators enter the digit-width
calculation; no table of Bernstein entries has to be replayed for this test. -/

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Mid
open Finset

private lemma abs_control {d i j : ℕ} {a b : ℝ} (hi : i ≤ d) (hj : j ≤ d)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |Transform.control d a b i j| ≤ 1 := by
  have h : ∑ k ∈ range (j+1), (i.choose k:ℝ) * (d-i).choose (j-k) = d.choose j := by
    have hv := Nat.add_choose_eq i (d-i) j
    rw [Nat.add_sub_of_le hi,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun u v => i.choose u * (d-i).choose v)] at hv
    exact_mod_cast hv.symm
  rw [Transform.control,abs_div,Nat.abs_cast,div_le_one (by exact_mod_cast Nat.choose_pos hj)]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans_eq h)
  intro k _
  rw [abs_mul,abs_mul,abs_mul,abs_pow,abs_pow,Nat.abs_cast,Nat.abs_cast]
  exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) ha)).trans
    (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) hb))

private lemma bounded_basis {d : ℕ} {a b : ℝ} {B : Basis}
    (h : B.Valid d a b) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    B.rows.all (Pack.bounded · B.den) := by
  refine List.all_eq_true.mpr fun r hr => List.all_eq_true.mpr fun v hv => ?_
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hv
  have hi' : i ≤ d := Nat.le_of_lt_succ (hi.trans_eq h.length)
  have hw := h.width i hi'
  rw [List.getElem?_eq_getElem hi,Option.getD_some] at hw
  have hj' : j ≤ d := Nat.le_of_lt_succ (hj.trans_eq hw)
  have he := h.entry i j hi' hj'
  rw [List.getElem?_eq_getElem hi,Option.getD_some,List.getElem?_eq_getElem hj,Option.getD_some] at he
  have bound : |(B.rows[i][j]:ℝ)| ≤ B.den := by
    rw [he,abs_mul,Nat.abs_cast]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (abs_control hi' hj' ha hb)
  apply decide_eq_true
  exact_mod_cast bound

/-- No signed output digit can reach the half-radix, for either channel
and on each of the four charts at the selected degrees. -/
theorem safe (b : Chart) : Pack.safe (b.radial 76) (b.spatial 100) 76 100 := by
  rw [Pack.safe,Bool.and_eq_true,Bool.and_eq_true]
  refine ⟨⟨bounded_basis (b.validR _) (by norm_num) ?_,bounded_basis (b.validX _) ?_ ?_⟩,?_⟩
  · cases b <;> norm_num [Chart.top,Chart.num,Chart.cap]
  · cases b <;> norm_num [Chart.lo]
  · cases b <;> norm_num [Chart.hi]
  cases b <;> decide +kernel

end SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Mid
