module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace FormulaComposition.Smooth.Grid

open Finset Polynomial

/-- Two divided differences, with a reflection to cancel the first-order tail. -/
noncomputable def difference (r : ℝ) (g : ℝ → ℝ) (x : ℝ) :=
  ((g x - g (-1)) / (x + 1) - (g r - g (-1)) / (r + 1)) / (x - r)

noncomputable def stencil (r : ℝ) (g : ℝ → ℝ) (x : ℝ) :=
  (-r / 2) * (difference r g x + difference r g (-x))

noncomputable def weight (m i : ℕ) : ℝ :=
  (-1 : ℝ) ^ m * (-1 : ℝ) ^ (2 * m - i) * (Nat.choose (2 * m) i : ℝ) / Nat.centralBinom m

noncomputable def node (m r i : ℕ) := 2 * (r : ℝ) * (i - (m : ℝ))

noncomputable def functional (m r : ℕ) (g : ℝ → ℝ) :=
  ∑ i ∈ range (2 * m + 1), weight m i * stencil r g (node m r i)

private theorem divide (P : ℝ[X]) (a : ℝ) :
    ∃ Q : ℝ[X], Q.natDegree ≤ P.natDegree ∧
      ∀ x : ℝ, x ≠ a → (P.eval x - P.eval a) / (x - a) = Q.eval x := by
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr (show IsRoot (P - C (P.eval a)) a by simp [IsRoot])
  refine ⟨Q, ?_, ?_⟩
  · by_cases h : P - C (P.eval a) = 0
    · rw [h, eq_comm, mul_eq_zero] at hQ
      simp [hQ.resolve_left (X_sub_C_ne_zero a)]
    exact (natDegree_le_of_dvd (show Q ∣ P - C (P.eval a) from
      ⟨_, hQ.trans (mul_comm _ _)⟩) h).trans (natDegree_sub_le _ _ |>.trans (by simp))
  · intro x hx
    have he := congrArg (eval x) hQ
    simp only [eval_sub, eval_C, eval_mul, eval_X] at he
    rw [he, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hx)]

private theorem difference_polynomial (P : ℝ[X]) (r : ℝ) (hr : 0 < r) :
    ∃ Q : ℝ[X], Q.natDegree ≤ P.natDegree ∧
      ∀ x : ℝ, x ≠ -1 → x ≠ r → difference r P.eval x = Q.eval x := by
  obtain ⟨Q, hQ, he⟩ := divide P (-1)
  obtain ⟨U, hU, hu⟩ := divide Q r
  refine ⟨U, hU.trans hQ, ?_⟩
  intro x hx hx'
  unfold difference
  simp only [sub_neg_eq_add] at he
  rw [he x hx, he r (by linarith), hu x hx']

theorem node_large {m r i : ℕ} (hi : i ≠ m) : 2 * (r : ℝ) ≤ |node m r i| := by
  rw [node, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * r)]
  apply le_mul_of_one_le_right (by positivity)
  rcases lt_or_gt_of_ne hi with h | h
  · have hh : (i : ℝ) + 1 ≤ m := by exact_mod_cast h
    linarith [neg_le_abs ((i : ℝ) - m)]
  · have hh : (m : ℝ) + 1 ≤ i := by exact_mod_cast h
    linarith [le_abs_self ((i : ℝ) - m)]

private theorem grid_zero (m r : ℕ) (b : ℝ) (Q : ℝ[X]) (hq : Q.natDegree < 2 * m) :
    ∑ i ∈ range (2 * m + 1), weight m i * Q.eval (b * node m r i) = 0 := by
  let T : ℝ[X] := C (b * (2 * r)) * (X - C (m : ℝ))
  have ht : T.natDegree ≤ 1 := by
    unfold T
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C, zero_add]
    exact (natDegree_sub_le _ _).trans (by rw [natDegree_X, natDegree_C]; decide)
  have hh : (Q.comp T).natDegree < 2 * m :=
    natDegree_comp_le.trans_lt (lt_of_le_of_lt (by simpa using Nat.mul_le_mul_left Q.natDegree ht) hq)
  have he := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hh) (0 : ℝ)
  rw [fwdDiff_iter_eq_sum_shift] at he
  simp only [Pi.zero_apply, nsmul_eq_mul, mul_one, zero_add, zsmul_eq_mul, eval_comp, T,
    eval_mul, eval_sub, eval_C, eval_X] at he
  push_cast at he
  refine Eq.trans ?_ (show (-1 : ℝ) ^ m / Nat.centralBinom m * _ = 0 from
    (congrArg ((-1 : ℝ) ^ m / Nat.centralBinom m * ·) he).trans (mul_zero _))
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [node, ← mul_assoc b]
  unfold weight; ring

/-- The annihilator uses no external approximate-degree theorem. -/
theorem functional_zero {m r : ℕ} (hr : 1 ≤ r) (P : ℝ[X]) (hp : P.natDegree < 2 * m) :
    functional m r P.eval = 0 := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨Q, hQ, he⟩ := difference_polynomial P r (by linarith)
  have ht (i : ℕ) : stencil r P.eval (node m r i) = -(r : ℝ) / 2 *
      (Q.eval (1 * node m r i) + Q.eval (-1 * node m r i)) := by
    have hne : node m r i ≠ -1 ∧ node m r i ≠ r ∧ -node m r i ≠ -1 ∧ -node m r i ≠ r := by
      by_cases hi : i = m
      · simp [node, hi]; linarith
      have hh := node_large (r := r) hi
      rcases le_total 0 (node m r i) with h | h
      · rw [abs_of_nonneg h] at hh; constructor <;> [skip; constructor <;> [skip; constructor]] <;> linarith
      · rw [abs_of_nonpos h] at hh; constructor <;> [skip; constructor <;> [skip; constructor]] <;> linarith
    rw [stencil, he _ hne.1 hne.2.1, he _ hne.2.2.1 hne.2.2.2, one_mul, neg_one_mul]
  unfold functional
  simp_rw [ht, mul_left_comm (weight _ _) (-(r : ℝ) / 2), mul_add]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, grid_zero _ _ _ Q (hQ.trans_lt hp),
    grid_zero _ _ _ Q (hQ.trans_lt hp), mul_zero, add_zero]

end FormulaComposition.Smooth.Grid
