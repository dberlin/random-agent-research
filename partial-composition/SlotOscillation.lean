module
public import SlotProjection
public import SlotLine
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
namespace PartialComposition.Secret.Linear.Slot.Triangle
open Finset Polynomial
open scoped Classical
noncomputable section

/-- The pin need not be a sign change. Only oscillation inside the box matters. -/
theorem signed_pin {n : ℕ} (hn : 2 ≤ n) {a B : ℝ} (ha : 0 < a)
    (small : a * (n:ℝ)^2 ≤ 1/16) (pos : 0 < B) {q : ℝ[X]} (deg : q.natDegree ≤ n)
    (box : ∀ u, a ≤ u → u ≤ 1 → |q.eval u - q.eval a| ≤ B) :
    |q.eval 0 - q.eval a| ≤ 8*a*n^2*B := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  let b := 1 / (n:ℝ)^2
  let r := 1 + 2 / ((n:ℝ)-1)
  have bp : 0 < b := by unfold b; positivity
  have bs : b ≤ 1/2 := by unfold b; gcongr; nlinarith
  have ab : 16*a ≤ b := by unfold b; rw [le_div_iff₀ (by positivity)]; linarith
  have rp : 1 < r := lt_add_of_pos_right _ (div_pos (by norm_num) (by linarith))
  have reach : 2*b ≤ (1-b)*((r-1)^2/(2*r)) := by
    rw [← mul_div_assoc (1-b), le_div_iff₀ (by linarith : 0 < 2*r)]
    apply le_of_eq
    have : (n:ℝ)-1 ≠ 0 := by linarith
    unfold b r; field_simp; ring
  have growth : r^(n-1) ≤ 15/2 := by
    have e : r^(n-1) ≤ Real.exp 2 := by
      simpa [r, Nat.cast_sub (show 1 ≤ n by omega)] using
        Real.one_add_div_pow_le_exp (m := n-1) (x := 2)
          ((neg_nonpos.mpr (Nat.cast_nonneg _)).trans (by norm_num))
    refine e.trans ?_
    rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1, Real.exp_one_lt_d9]
  by_cases nz : q - C (q.eval a) = 0
  · have eq := congrArg (eval 0) nz
    rw [eval_sub, eval_C, eval_zero] at eq
    rw [eq, abs_zero]; positivity
  obtain ⟨p,fac⟩ := (dvd_iff_isRoot (p := q - C (q.eval a)) (a := a)).mpr (by simp [IsRoot])
  have ev (u : ℝ) : q.eval u - q.eval a = (u-a)*p.eval u := by
    simpa using congrArg (eval u) fac
  have pd : p.natDegree ≤ n-1 := by
    have bd := (natDegree_sub_le q (C (q.eval a))).trans (max_le deg (by simp))
    have pn : p ≠ 0 := fun e => nz (by rw [fac,e,mul_zero])
    rw [fac, natDegree_mul (X_sub_C_ne_zero a) pn, natDegree_X_sub_C] at bd
    omega
  have gap : 0 < b-a := by linarith
  have est := line_bound ((natDegree_C_mul_le ((b-a)/B) p).trans pd) bp.le bs rp reach (by
    intro u bu u1
    rw [eval_mul, eval_C, abs_mul, abs_of_pos (div_pos gap pos), div_mul_eq_mul_div,
      div_le_iff₀ pos, one_mul]
    calc
      _ ≤ (u-a)*|p.eval u| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ = |q.eval u - q.eval a| := by rw [ev, abs_mul, abs_of_nonneg (by linarith : 0 ≤ u-a)]
      _ ≤ B := box u (by linarith) u1)
  have upper := est.trans growth
  rw [eval_mul, eval_C, abs_mul, abs_of_pos (div_pos gap pos), div_mul_eq_mul_div,
    div_le_iff₀ pos] at upper
  have p0 : |p.eval 0| ≤ 8*n^2*B := by
    have z : b * |p.eval 0| ≤ 8*B := by
      linarith [mul_le_mul_of_nonneg_right ab (abs_nonneg (p.eval 0))]
    unfold b at z
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)] at z
    linarith
  rw [ev, zero_sub, abs_mul, abs_neg, abs_of_pos ha]
  exact (mul_le_mul_of_nonneg_left p0 ha.le).trans_eq (by ring)

variable {S : Type} [DecidableEq S] [Fintype S] {a M : ℝ} {x : S → ℝ} {i : S}
  {Q : (S → ℝ) → ℝ}

private theorem jump_bound (m : ℕ) (hm : 0 < m) (u : ℝ)
    (osc : (∑ T ∈ (univ.erase i).powerset, 8^T.card *
      |Q (Function.update (pin a x T) i u) - Q (Function.update (pin a x T) i a)|) ≤ M) :
    |(project a x i Q m u - project a x i Q (m/2) u) -
      (project a x i Q m a - project a x i Q (m/2) a)| ≤ 4*M/m := by
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  rw [le_div_iff₀ mp, mul_comm]
  unfold project
  simp only [← sum_sub_distrib, ← sub_mul, ← mul_sub]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) mp.le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left osc (by norm_num : (0:ℝ) ≤ 4))
  rw [mul_sum, mul_sum]
  apply sum_le_sum; intro T _
  rw [abs_mul, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (jump _ _ _) (abs_nonneg _)

/-- Telescope the degree-reduced sections. The `1/m` in the coefficient
    jump turns quadratic extrapolation loss into linear loss. -/
theorem project_bound {d : ℕ} (w : Weighted S d Q) (low : d < 2 * Fintype.card S)
    (ha : 0 < a) (pos : 0 < M)
    (osc : ∀ u, a ≤ u → u ≤ 1 → (∑ T ∈ (univ.erase i).powerset, 8^T.card *
      |Q (Function.update (pin a x T) i u) - Q (Function.update (pin a x T) i a)|) ≤ M)
    (m : ℕ) (small : a * (2*(m:ℝ))^2 ≤ 1/16) :
    |project a x i Q m 0 - project a x i Q m a| ≤ 256*a*m*M := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    obtain ⟨p,hp,ep⟩ := project_degree w low a x i m
    by_cases zero : m = 0
    · subst m
      rw [← ep, ← ep, eq_C_of_natDegree_eq_zero (show p.natDegree = 0 by omega)]
      simp
    have mp : (0:ℝ) < m := by positivity
    have half : ((m/2:ℕ):ℝ) * 2 ≤ m := by exact_mod_cast Nat.div_mul_le_self m 2
    have prev := ih (m/2) (by omega) (le_trans (by gcongr; omega) small)
    obtain ⟨q,hq,eq⟩ := project_degree w low a x i (m/2)
    have step := signed_pin (n := 2*m) (by omega) ha (by push_cast; exact small)
      (show 0 < 4*M/m by positivity) ((natDegree_sub_le p q).trans (max_le hp (by omega))) (by
        intro u au u1
        rw [eval_sub, eval_sub, ep, eq, ep, eq]
        exact jump_bound m (by omega) u (osc u au u1))
    rw [eval_sub, eval_sub, ep, eq, ep, eq] at step
    have arith : 8*a*(↑(2*m):ℝ)^2*(4*M/m) = 128*a*m*M := by push_cast; field_simp; ring
    rw [arith] at step
    have cost := mul_le_mul_of_nonneg_left half (show 0 ≤ 128*a*M by positivity)
    rw [abs_le] at step prev ⊢
    constructor <;> linarith

#check signed_pin
#print axioms signed_pin
#check project_bound
#print axioms project_bound
end
end PartialComposition.Secret.Linear.Slot.Triangle
