module
public import GridGap
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.FieldSimp
@[expose] public section

/-! A discrete replacement for the polynomial derivative bound. A centered
finite difference applied to a polynomial on square-spaced nodes controls
its divided difference at the center by a summable sequence. -/
namespace MissingWord
open Finset Polynomial
noncomputable section

private theorem wing (f : ℕ → ℝ) (n : ℕ) {B : ℝ} (pos : 0 ≤ B)
    (bound : ∀ j < n, ((j : ℝ) + 1)^2 * |f j| ≤ B) :
    |∑ j ∈ range n, f j| ≤ 2 * B := by
  have aux (k : ℕ) (hk : k ≤ n) :
      |∑ j ∈ range k, f j| ≤ 2 * B - 2 * B / (k + 1 : ℝ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have a := bound k hk
      have t : |f k| ≤ 2 * B / (k + 1 : ℝ) - 2 * B / (k + 2 : ℝ) := by
        field_simp
        nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) k)
          (show 0 ≤ (k : ℝ) + 1 by positivity)) (abs_nonneg (f k))]
      rw [sum_range_succ, Nat.cast_succ]
      apply (abs_add_le _ _).trans
      rw [show (k : ℝ) + 1 + 1 = k + 2 by ring]
      linarith [ih (Nat.le_of_succ_le hk)]
  exact (aux n le_rfl).trans (sub_le_self _ (by positivity))

private theorem center (P : ℝ[X]) (n : ℕ) (deg : P.natDegree < 2*n)
    {B : ℝ} (pos : 0 ≤ B)
    (bound : ∀ j : ℕ, j < n → ∀ t : ℝ, t^2 = ((j : ℝ) + 1)^2 →
      t^2 * |P.eval t| ≤ B) : |P.eval 0| ≤ 4 * B := by
  let C₀ : ℝ := (2*n).choose n
  have cp : 0 < C₀ := by
    unfold C₀
    exact_mod_cast Nat.choose_pos (show n ≤ 2*n by omega)
  let term (i : ℕ) := ((-1 : ℤ) ^ (2*n - i) * (2*n).choose i) • P.eval (-(n:ℝ) + i)
  have norm (i : ℕ) : |term i| = ((2*n).choose i : ℝ) * |P.eval (-(n:ℝ) + i)| := by
    simp [term, zsmul_eq_mul, abs_mul, abs_pow]
  have side (j : ℕ) (hj : j < n) (i : ℕ) (hi : (-(n:ℝ) + i)^2 = ((j:ℝ)+1)^2) :
      ((j : ℝ) + 1)^2 * |term i| ≤ C₀ * B := by
    have h : ((2*n).choose i : ℝ) ≤ C₀ := by
      have h := Nat.choose_le_middle i (2*n)
      rw [show 2*n/2 = n by omega] at h
      exact Nat.cast_le.mpr h
    rw [norm, mul_left_comm, ← hi]
    exact mul_le_mul h (bound j hj _ hi) (by positivity) cp.le
  have left : |∑ i ∈ range n, term i| ≤ 2 * (C₀ * B) := by
    rw [← sum_range_reflect]
    apply wing _ _ (mul_nonneg cp.le pos)
    intro j hj
    apply side j hj
    rw [Nat.cast_sub (by omega : j ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    ring
  have right : |∑ i ∈ range n, term (n+1+i)| ≤ 2 * (C₀ * B) := by
    apply wing _ _ (mul_nonneg cp.le pos)
    intro j hj
    apply side j hj
    push_cast
    ring
  have z : ∑ i ∈ range (2*n+1), term i = 0 := by
    have a := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt deg) (-(n:ℝ))
    rw [fwdDiff_iter_eq_sum_shift] at a
    simpa only [term, nsmul_eq_mul, mul_one, Pi.zero_apply] using a
  rw [show 2*n+1 = n+1+n by omega, sum_range_add, sum_range_succ] at z
  have eq : term n = -((∑ i ∈ range n, term i) + ∑ i ∈ range n, term (n+1+i)) := by linarith
  have h := abs_add_le (∑ i ∈ range n, term i) (∑ i ∈ range n, term (n+1+i))
  rw [← abs_neg ((∑ i ∈ range n, term i) + ∑ i ∈ range n, term (n+1+i)),
    ← eq, norm, neg_add_cancel] at h
  apply le_of_mul_le_mul_left _ cp
  change C₀ * |P.eval 0| ≤ _ at h
  linarith

/-- From every grid point there are d+1 squares in at least one direction,
with step magnitude at least h. In particular this holds on any integer
interval of length at least 2 h (d+1)^2 for a positive integral h. -/
theorem square_smooth {S : Finset ℝ} {d : ℕ} {L h : ℝ} (hl : 0 ≤ L) (hh : 0 < h)
    (room : ∀ x ∈ S, ∃ a : ℝ, h ≤ |a| ∧
      ∀ j : ℕ, j < d+1 → x + a * ((j:ℝ)+1)^2 ∈ S) : Smooth S d L (48 * L / h) := by
  intro q dq small x hx y hy
  have diff (z : ℝ) (hz : z ∈ S) : |q.eval z - q.eval y| ≤ 6 * L := by
    linarith [(abs_sub _ _).trans (add_le_add (small z hz) (small y hy))]
  rw [div_mul_eq_mul_div, le_div_iff₀ hh]
  by_cases far : h ≤ 2 * |x - y|
  · nlinarith [mul_le_mul_of_nonneg_right (diff x hx) hh.le, mul_le_mul_of_nonneg_left far hl,
      mul_nonneg hl (abs_nonneg (x-y))]
  obtain ⟨a,ha,grid⟩ := room x hx
  let v := q /ₘ (X - C y)
  have slope (z : ℝ) : |q.eval z - q.eval y| = |z - y| * |v.eval z| := by
    have e := congrArg (fun w : ℝ[X] => w.eval z) (modByMonic_add_div q (X - C y))
    simp only [modByMonic_X_sub_C_eq_C_eval, eval_add, eval_C, eval_mul, eval_sub, eval_X] at e
    rw [← abs_mul, show q.eval z - q.eval y = (z - y) * v.eval z by unfold v; linarith]
  let P := C h * v.comp (C x + C a * X^2)
  have degree : P.natDegree < 2 * (d+1) := by
    have dv : v.natDegree ≤ d := by
      unfold v
      rw [natDegree_divByMonic _ (monic_X_sub_C y)]
      omega
    have da : (C x + C a * X^2).natDegree ≤ 2 := by
      apply natDegree_add_le_of_degree_le
      · simp
      · exact (natDegree_C_mul_le _ _).trans (by simp)
    exact lt_of_le_of_lt ((natDegree_C_mul_le _ _).trans
      (natDegree_comp_le.trans (Nat.mul_le_mul dv da))) (by omega)
  have ev (t : ℝ) : |P.eval t| = h * |v.eval (x + a * t^2)| := by
    simp only [P, eval_mul, eval_comp, eval_add, eval_C, eval_pow, eval_X, abs_mul,
      abs_of_pos hh]
  have mid : |P.eval 0| ≤ 4 * (12 * L) := by
    apply center P (d+1) degree (by positivity)
    intro j hj t ht
    let z := x + a * t^2
    have hz : z ∈ S := by unfold z; rw [ht]; exact grid j hj
    have ht1 : 1 ≤ t^2 := by rw [ht]; nlinarith [Nat.cast_nonneg (α := ℝ) j]
    have dist : t^2 * h ≤ 2 * |z - y| := by
      have tr := abs_sub_le z y x
      rw [abs_sub_comm y x, show z - x = a * t^2 by unfold z; ring,
        abs_mul, abs_of_nonneg (sq_nonneg t)] at tr
      nlinarith [mul_le_mul_of_nonneg_right ha (sq_nonneg t), mul_le_mul_of_nonneg_right ht1 hh.le]
    have u := diff z hz
    rw [slope] at u
    rw [ev, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right dist (abs_nonneg (v.eval z))).trans (by linarith)
  rw [ev, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at mid
  rw [slope]
  linarith [mul_le_mul_of_nonneg_left mid (abs_nonneg (x-y))]

#print axioms square_smooth
end
end MissingWord
