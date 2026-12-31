module

public import HardLadder
public import LadderScale

@[expose] public section
noncomputable section
namespace Multi.Hard
open Filter Multi.LadderRounding

theorem unbounded : Tendsto (fun j => (dyadic j).n) atTop atTop := by
  rw [tendsto_atTop]
  intro k
  filter_upwards [eventually_ge_atTop k] with j hj
  rw [dyadic_size]
  exact (hj.trans (Nat.le_add_right j 3)).trans Nat.lt_two_pow_self.le

theorem scaled {L : ℕ} (hL : 1 ≤ L) : Tendsto (fun m : ℕ => m/L) atTop atTop := by
  rw [tendsto_atTop]
  intro k
  filter_upwards [eventually_ge_atTop (k*L)] with m hm
  exact (Nat.le_div_iff_mul_le hL).mpr hm

theorem log_size (j : ℕ) : Real.logb 2 (dyadic j).n = (j:ℝ)+3 := by
  rw [dyadic_size,Nat.cast_pow,Nat.cast_ofNat,Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2),mul_one]
  simp only [Nat.cast_add,Nat.cast_ofNat]

theorem half_size (j : ℕ) : (1/2:ℝ) * (dyadic j).n = (dyadic j).b := by
  rw [dyadic_bits,dyadic_size,pow_succ]
  push_cast
  ring

/-- One estimate accounts for both the adaptive p·log n denominator and
    the depth-D log^(D+1) denominator. -/
theorem gain {a ε : ℝ} (ha : 0 < a) (he : 0 < ε) (d : ℕ) {p : ℕ → ℕ}
    (queries : ∀ᶠ j in atTop, 1 ≤ p j ∧ (p j:ℝ) ≤ ((dyadic j).n:ℝ)^(1-ε)) :
    ∀ᶠ j in atTop, ((dyadic j).n:ℝ)^(ε/2) ≤
      a * (dyadic j).b / ((p j:ℝ) * (Real.logb 2 (dyadic j).n)^d) := by
  filter_upwards [queries,pay_log_pow unbounded (half_pos he) (half_pos ha) d] with j hj log
  have npos : 0 < ((dyadic j).n:ℝ) := by rw [dyadic_size]; positivity
  have lpos : 0 < Real.logb 2 (dyadic j).n := by rw [log_size]; positivity
  have ppos : 0 < (p j:ℝ) := Nat.cast_pos.mpr hj.1
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul hj.2 log (by positivity) (by positivity)) (by positivity)).trans ?_
  rw [← half_size]
  let n : ℝ := (dyadic j).n
  calc
    _ = a/2 * (n^(ε/2) * n^(1-ε) * n^(ε/2)) := by unfold n; ring
    _ = a/2 * n := by
      rw [← Real.rpow_add npos,← Real.rpow_add npos,show ε/2+(1-ε)+ε/2 = 1 by ring,Real.rpow_one]
    _ ≤ a * (1/2 * (dyadic j).n) := le_of_eq (by unfold n; ring)

/-- Uniform lower bound at every input length m, not just a subsequence.
    The additive shift in the graph exponent absorbs the rounding in m/L. -/
theorem transfer {L : ℕ} (hl : 1 ≤ L) {a : ℝ} (ha : 0 < a) (m : ℕ) :
    (2:ℝ)^((a/L)*m) ≤ ((dyadic (m/L)).n:ℝ)^a := by
  have hp : 0 < (L:ℝ) := Nat.cast_pos.mpr hl
  have bound : m ≤ (m/L+3)*L := by
    have e := Nat.div_add_mod m L
    have t := Nat.mod_lt m hl
    rw [Nat.add_mul,Nat.mul_comm (m/L) L]
    omega
  have real : (m:ℝ) ≤ ((↑(m/L : ℕ):ℝ)+3)*L := by exact_mod_cast bound
  rw [dyadic_size,Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
  rw [div_mul_eq_mul_div,div_le_iff₀ hp]
  push_cast
  exact (mul_le_mul_of_nonneg_left real ha.le).trans_eq (by ring)

end Multi.Hard
