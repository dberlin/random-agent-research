module
public import SlotLine

@[expose] public section
namespace PartialComposition.Secret.Linear.Slot
open Polynomial

private theorem radius_pow {k : ℕ} (hk : 0 < k) :
    (1 + 1 / (2 * (k : ℝ))) ^ k ≤ 2 := by
  have h : (1 : ℝ) ≤ k := by exact_mod_cast hk
  let d := 1 / (2 * (k : ℝ))
  have hd : d ≤ 1 / 2 := by unfold d; gcongr; linarith
  have lo : (1 : ℝ) / 2 ≤ (1 + -d) ^ k := by
    refine le_trans ?_ (one_add_mul_le_pow (by linarith : -2 ≤ -d) k)
    unfold d
    have hp : (0 : ℝ) < k := by positivity
    apply le_of_eq
    field_simp
    ring
  have hi : (1 + d) ^ k * (1 + -d) ^ k ≤ 1 := by
    rw [← mul_pow]
    have dp : 0 < d := by unfold d; positivity
    exact pow_le_one₀ (mul_nonneg (by positivity) (by linarith)) (by nlinarith)
  have dp : 0 < d := by unfold d; positivity
  change (1 + d) ^ k ≤ 2
  linarith [mul_le_mul_of_nonneg_left lo (by positivity : 0 ≤ (1 + d) ^ k)]

/-- Extrapolate the divided difference from a box separated from the pin. -/
theorem pin_estimate {k : ℕ} (hk : 0 < k) {a M : ℝ} (ha : 0 < a)
    (small : a * (512*(k:ℝ)^3) ≤ 1) (pos : 0 < M) {q : Polynomial ℝ}
    (deg : q.natDegree ≤ k) (neg : q.eval 0 < 0)
    (box : ∀ x, a ≤ x → x ≤ 1 → 0 ≤ q.eval x ∧ q.eval x ≤ M) :
    q.eval a ≤ M / (4*k) := by
  have h : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0 : ℝ) < k := by positivity
  let b := 1 / (32 * (k : ℝ)^2)
  let r := 1 + 1 / (2 * (k : ℝ))
  have bp : 0 < b := by unfold b; positivity
  have bs : b ≤ 1 / 32 := by unfold b; gcongr; nlinarith
  have gap : 16 * k * a ≤ b := by
    unfold b
    rw [le_div_iff₀ (by positivity)]
    linarith only [small]
  have ab : 2*a ≤ b := by nlinarith [mul_le_mul_of_nonneg_right h ha.le]
  have qa := box a le_rfl (by linarith)
  have rp : 1 < r := by unfold r; simp [hp]
  have rs : r ≤ 1 + 1 / 2 := by unfold r; gcongr; linarith
  have reach : 2*b ≤ (1-b)*((r-1)^2/(2*r)) := by
    rw [← mul_div_assoc (1-b), le_div_iff₀ (by linarith : 0 < 2*r)]
    have sq : (r-1)^2 = 8*b := by unfold r b; field_simp; ring
    rw [sq]
    nlinarith [mul_le_mul_of_nonneg_left rs bp.le, mul_le_mul_of_nonneg_left bs bp.le]
  obtain ⟨p, fac⟩ := (dvd_iff_isRoot (p := q - C (q.eval a)) (a := a)).mpr
    (by simp [IsRoot])
  have ev (x : ℝ) : q.eval x - q.eval a = (x-a) * p.eval x := by
    simpa using congrArg (eval x) fac
  have nz : q - C (q.eval a) ≠ 0 := by
    intro eq
    have e := congrArg (eval 0) eq
    simp only [eval_sub, eval_C, eval_zero] at e
    linarith [qa.1]
  have pd : p.natDegree ≤ k :=
    (natDegree_le_of_dvd ⟨X - C a, fac.trans (mul_comm _ _)⟩ nz).trans
      ((natDegree_sub_le _ _).trans (max_le deg (by simp)))
  have u := line_bound ((natDegree_C_mul_le (b / 2 / M) p).trans pd)
    bp.le (by linarith) rp reach (by
      intro x bx x1
      have qx := box x (by linarith) x1
      rw [eval_mul, eval_C, abs_mul, abs_of_pos (by positivity : 0 < b / 2 / M),
        div_mul_eq_mul_div, div_le_iff₀ pos, one_mul]
      calc
        _ ≤ (x-a) * |p.eval x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ = |q.eval x - q.eval a| := by
          rw [ev, abs_mul, abs_of_nonneg (by linarith : 0 ≤ x-a)]
        _ ≤ M := abs_le.mpr (by constructor <;> linarith [qx.1, qx.2, qa.1, qa.2]))
  have upper := (le_abs_self _).trans (u.trans (radius_pow hk))
  rw [eval_mul, eval_C, div_mul_eq_mul_div, div_le_iff₀ pos] at upper
  have pp : 0 ≤ p.eval 0 := by
    by_contra! hn
    nlinarith [ev 0, qa.1]
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right gap pp, upper,
    congrArg (fun t : ℝ => t * (k : ℝ)) (ev 0), mul_neg_of_neg_of_pos neg hp]

#check pin_estimate
#print axioms pin_estimate
end PartialComposition.Secret.Linear.Slot
