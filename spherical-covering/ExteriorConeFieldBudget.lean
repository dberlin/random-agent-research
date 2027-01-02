module

public import ExteriorConeMiddleBudget

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone
open Finset Real

variable {s : Strip} {n : ℕ} {K : ℝ}

private lemma total_range (f : ℕ → ℕ) (m : ℕ) : total f m = ∑ i ∈ range m, f i := by
  induction m with
  | zero => simp [total]
  | succ m ih => rw [total, sum_range_succ, ih]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
private lemma scalar_charge (s : Strip) :
    total (fun i => total (fun j => Binary.charge (literal s i j 0)) (nt s)) (nr s) ≤
      2 * Binary.scale := by
  cases s <;> decide +kernel

theorem L_le_two (hs : s.Covers n K) : |L s n K| ≤ 2 := by
  obtain ⟨hx,hy⟩ := coords hs
  have hk : 0 < width s := by unfold width; omega
  have hp : 0 < (Binary.scale : ℝ) := by unfold Binary.scale; positivity
  have h := scalar_charge s
  simp only [total_range] at h
  unfold L field
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (b :=
    ∑ i ∈ range (nr s), ∑ j ∈ range (nt s),
      (Binary.charge (literal s i j 0) : ℝ) / Binary.scale) ?_ ?_)
  · refine sum_le_sum fun i hi => (abs_sum_le_sum_abs _ _).trans ?_
    refine sum_le_sum fun j hj => ?_
    rw [abs_mul, abs_mul, C16.weight,
      Binary.charge_eq (rounded (mem_range.mp hi) (mem_range.mp hj) hk)]
    exact (mul_le_of_le_one_right (by positivity) (cheb_bound hy j)).trans
      (mul_le_of_le_one_right (by positivity) (cheb_bound hx i))
  simp only [← sum_div, div_le_iff₀ hp]
  exact_mod_cast h

theorem field_budget (hs : s.Covers n K) :
    (∑ i ∈ range (degree s+1), (|H s n K i| + |C s n K i| + |B s n K i|)) ≤ 30 := by
  rw [sum_add_distrib, sum_add_distrib]
  linarith only [joint_bound hs, mass_le s, abs_nonneg (L s n K)]

end SphericalCovering.AngularLoss.Exterior.C16.Cone
