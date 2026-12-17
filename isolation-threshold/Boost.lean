import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Half

private theorem boost_factor {γ a c : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (ha : a = 0 ∨ a = 1) (hc : c = 0 ∨ c = 1) :
    Real.exp (γ / 2 * (c - a)) ≤ 1 + γ ^ 2 / 4 - γ / 2 * (a - c) := by
  have hd : |c - a| ≤ 1 := by
    rcases ha with rfl | rfl <;> rcases hc with rfl | rfl <;> norm_num
  have hx : |γ / 2 * (c - a)| ≤ γ / 2 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < γ / 2)]
    exact mul_le_of_le_one_right (by positivity) hd
  have hsq := sq_le_sq.mpr (hx.trans (le_abs_self _))
  have he := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (hx.trans (by linarith)))).2
  linarith only [hsq, he]

/-- A test with positive edge against every distribution on pairs can be boosted
to a single list whose scores strictly separate the two classes. -/

theorem boost {Y N T : Type*} [Fintype Y] [Fintype N] [Nonempty Y] [Nonempty N]
    (D : T → Y ⊕ N → ℝ) {γ : ℝ} {b steps : ℕ}
    (hbin : ∀ t x, D t x = 0 ∨ D t x = 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hsize : (Fintype.card (Y × N) : ℝ) ≤ 2 ^ b)
    (hsteps : 16 ≤ (steps : ℝ) * γ ^ 2)
    (hweak : ∀ w : Y × N → ℝ, (∀ p, 0 ≤ w p) → (∑ p, w p) = 1 →
      ∃ t, γ ≤ ∑ p, w p * (D t (.inl p.1) - D t (.inr p.2))) :
    ∃ l : List T, l.length ≤ steps * (b + 1) ∧ ∀ y n,
      (l.map (fun t => D t (.inr n))).sum < (l.map (fun t => D t (.inl y))).sum := by
  -- A tied or misordered pair contributes at least one to the potential.
  let W (l : List T) (p : Y × N) := Real.exp (γ / 2 *
    ((l.map (fun t => D t (.inr p.2))).sum - (l.map (fun t => D t (.inl p.1))).sum))
  have hW (l : List T) (p : Y × N) : 0 < W l p := Real.exp_pos _
  have step (l : List T) : ∃ t, (∑ p, W (t :: l) p) ≤
      (∑ p, W l p) * Real.exp (-(γ ^ 2 / 4)) := by
    let S := ∑ p, W l p
    have hS : 0 < S := Finset.sum_pos (fun p _ => hW l p) Finset.univ_nonempty
    let w := fun p => W l p / S
    have hw : (∑ p, w p) = 1 := by
      simp only [w, div_eq_mul_inv, ← Finset.sum_mul]
      exact mul_inv_cancel₀ hS.ne'
    obtain ⟨t, ht⟩ := hweak w (fun p => (div_pos (hW l p) hS).le) hw
    let d := fun p : Y × N => D t (.inl p.1) - D t (.inr p.2)
    have hgain : γ * S ≤ ∑ p, W l p * d p := by
      refine (mul_le_mul_of_nonneg_right ht hS.le).trans_eq ?_
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p _
      rw [mul_right_comm, show w p * S = W l p from div_mul_cancel₀ _ hS.ne']
    refine ⟨t, ?_⟩
    calc
      (∑ p, W (t :: l) p) ≤ ∑ p, (W l p * (1 + γ ^ 2 / 4) -
          γ / 2 * (W l p * d p)) := by
        apply Finset.sum_le_sum
        intro p _
        have hupdate : W (t :: l) p = W l p *
            Real.exp (γ / 2 * (D t (.inr p.2) - D t (.inl p.1))) := by
          simp only [W, List.map_cons, List.sum_cons, ← Real.exp_add]
          congr 1
          ring
        rw [hupdate]
        refine (mul_le_mul_of_nonneg_left
          (boost_factor hγ hγ1 (hbin t (.inl p.1)) (hbin t (.inr p.2))) (hW l p).le).trans_eq ?_
        dsimp [d]
        ring
      _ = S * (1 + γ ^ 2 / 4) - γ / 2 * (∑ p, W l p * d p) := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ S * Real.exp (-(γ ^ 2 / 4)) := by
        linarith only [mul_le_mul_of_nonneg_left hgain hγ.le,
          mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(γ ^ 2 / 4))) hS.le]
  have iterate (k : ℕ) : ∃ l : List T, l.length = k ∧
      (∑ p, W l p) ≤ Real.exp (b - (k : ℝ) * (γ ^ 2 / 4)) := by
    induction k with
    | zero =>
      refine ⟨[], rfl, ?_⟩
      simp only [W, List.map_nil, List.sum_nil, sub_self, mul_zero, Real.exp_zero,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Nat.cast_zero,
        zero_mul, sub_zero]
      refine hsize.trans ?_
      rw [← mul_one (b : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
    | succ k ih =>
      obtain ⟨l, hl, hpot⟩ := ih
      obtain ⟨t, ht⟩ := step l
      refine ⟨t :: l, by simp [hl], ht.trans ?_⟩
      refine (mul_le_mul_of_nonneg_right hpot (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add, Nat.cast_succ]
      congr 1
      ring
  obtain ⟨l, hl, hpot⟩ := iterate (steps * (b + 1))
  have hsmall : (∑ p, W l p) < 1 := by
    refine hpot.trans_lt (Real.exp_lt_one_iff.mpr ?_)
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hsteps (by positivity : 0 ≤ (b : ℝ) + 1),
      Nat.cast_nonneg (α := ℝ) b]
  refine ⟨l, hl.le, fun y n => ?_⟩
  have hpair : W l (y, n) < 1 :=
    (Finset.single_le_sum (fun p _ => (hW l p).le) (Finset.mem_univ (y, n))).trans_lt hsmall
  exact sub_neg.mp (neg_of_mul_neg_right (Real.exp_lt_one_iff.mp hpair) (by positivity))

end Half
