module

public import SplitAtoms

@[expose] public section

namespace GeodesicConsensus.Split
open Finset
open scoped Classical
noncomputable section

/-- A trapezoid bound for an odd power. Induct in steps of two, using
monotonicity of the previous odd power for the two cross terms. -/
private lemma trapezoid (n : ℕ) {a b : ℝ} (ab : a ≤ b) :
    2 * (b^(2*n+1) - a^(2*n+1)) ≤
      (2*(n:ℝ)+1) * (b-a) * (b^(2*n) + a^(2*n)) := by
  induction n with
  | zero => simp; linarith
  | succ n ih =>
    have odd : Odd (2*n+1) := ⟨n,rfl⟩
    have pos := sub_nonneg.mpr (odd.pow_le_pow.mpr ab)
    have step : a*b * (b^(2*n+1) - a^(2*n+1)) * 2 ≤
        a*b * ((2*(n:ℝ)+1) * (b-a) * (b^(2*n)+a^(2*n))) ∨ a*b ≤ 0 := by
      rcases le_total (a*b) 0 with h|h
      · exact Or.inr h
      · left; rw [mul_assoc,mul_comm _ (2:ℝ)]; exact mul_le_mul_of_nonneg_left ih h
    have bd : a*b * (b^(2*n+1) - a^(2*n+1)) * 2 ≤
        (2*(n:ℝ)+1) * (b-a) * (b^(2*n+2)+a^(2*n+2)) := by
      rcases step with h|h
      · have e := mul_nonneg (show 0 ≤ (2*(n:ℝ)+1) * (b-a) by exact mul_nonneg (by positivity) (sub_nonneg.mpr ab))
          (mul_nonneg (sub_nonneg.mpr ab) pos)
        rw [pow_succ,pow_succ a (2*n)] at e
        refine h.trans ?_
        rw [pow_add b (2*n) 2,pow_add a (2*n) 2]; linarith only [e]
      · apply le_trans (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h pos) (by norm_num))
        rw [pow_add,pow_add a]
        exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr ab))
          (add_nonneg (mul_nonneg (Even.pow_nonneg (even_two_mul n) b) (sq_nonneg b))
            (mul_nonneg (Even.pow_nonneg (even_two_mul n) a) (sq_nonneg a)))
    rw [Nat.mul_succ,Nat.cast_succ,pow_succ,pow_succ a (2*n+2)]
    rw [pow_add b (2*n) 2,pow_add a (2*n) 2,pow_succ b (2*n),pow_succ a (2*n)] at bd
    rw [pow_add b (2*n) 2,pow_add a (2*n) 2]; linarith only [bd]

variable {I : Type} [Fintype I] [DecidableEq I]

private def up (R : Finset I) (k j : ℕ) : ℝ := (R.card - (j : ℝ)) * (k - (j : ℝ))

def drift (R : Finset I) (k j : ℕ) : ℝ := Fintype.card I * (j : ℝ) - k * (R.card : ℝ)

private lemma rates (R : Finset I) {k : ℕ} {x : Word I} (hx : x ∈ layer I k) :
    0 ≤ up R k (red R x) ∧ 2 * up R k (red R x) + drift R k (red R x) ≤
      (k : ℝ) * (Fintype.card I - (k : ℝ)) := by
  have all : red R x + red Rᶜ x = k := (sum_add_sum_compl R (fun i => (x i).toNat)).trans (mem_layer.mp hx)
  have le (S : Finset I) : red S x ≤ S.card := by
    calc
      _ ≤ ∑ _i ∈ S, 1 := sum_le_sum fun i _ => by cases x i <;> decide
      _ = _ := by simp
  have a : (red R x : ℝ) ≤ R.card := by exact_mod_cast le R
  have b : (red R x : ℝ) ≤ k := by exact_mod_cast (show red R x ≤ k by omega)
  have c : 0 ≤ (Fintype.card I : ℝ) - R.card - k + red R x := by
    have e := le Rᶜ
    rw [card_compl] at e
    have h : k + R.card ≤ Fintype.card I + red R x := by have := card_le_univ R; omega
    have real : (k : ℝ) + R.card ≤ Fintype.card I + (red R x : ℝ) := by exact_mod_cast h
    linarith
  unfold up drift
  exact ⟨mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b),by
    linarith only [mul_nonneg (sub_nonneg.mpr b) c,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) (red R x)) (sub_nonneg.mpr a)]⟩

/-- Gaussian even-moment recursion for sampling without replacement. -/
theorem moment_step (R : Finset I) (k n : ℕ) :
    2 * (∑ x ∈ layer I k, drift R k (red R x) ^ (2*(n+1))) ≤
      (2*(n:ℝ)+1) * Fintype.card I * (k * ((Fintype.card I : ℝ) - k)) *
        (∑ x ∈ layer I k, drift R k (red R x) ^ (2*n)) := by
  let D := drift R k
  let U := up R k
  let c := (2*(n:ℝ)+1) * Fintype.card I
  let T := layer I k
  let X := red R
  have transfer : (∑ x ∈ T, U (X x) * D (X x+1) ^ (2*n)) =
      ∑ x ∈ T, (U (X x) + D (X x)) * D (X x) ^ (2*n) := by
    have h : (∑ x ∈ T, D (X x) * D (X x)^(2*n)) =
        ∑ x ∈ T, U (X x) * (D (X x+1)^(2*n) - D (X x)^(2*n)) :=
      by_parts R k (fun i => D i ^ (2*n))
    simp only [mul_sub,sum_sub_distrib] at h
    simp only [add_mul,sum_add_distrib,add_comm (∑ x ∈ T, U (X x) * D (X x) ^ (2*n))]
    exact (eq_sub_iff_add_eq.mp h).symm
  have identity : (∑ x ∈ T, D (X x) ^ (2*(n+1))) =
      ∑ x ∈ T, U (X x) * (D (X x+1) ^ (2*n+1) - D (X x) ^ (2*n+1)) := by
    refine Eq.trans ?_ (by_parts R k (fun i => D i ^ (2*n+1)))
    apply sum_congr rfl; intro x _
    rw [Nat.mul_succ,pow_succ _ (2*n+1),mul_comm]
    rfl
  change 2 * (∑ x ∈ T, D (X x) ^ (2*(n+1))) ≤ c * _ * (∑ x ∈ T, D (X x) ^ (2*n))
  rw [identity,mul_sum]
  calc
    _ ≤ c * ∑ x ∈ T, (U (X x) * D (X x+1)^(2*n) + U (X x) * D (X x)^(2*n)) := by
      rw [mul_sum]; apply sum_le_sum; intro x hx
      have e : D (X x+1) - D (X x) = (Fintype.card I : ℝ) := by simp [D,drift]; ring
      have h := trapezoid n (show D (X x) ≤ D (X x+1) by apply sub_nonneg.mp; rw [e]; positivity)
      rw [e] at h
      have m := mul_le_mul_of_nonneg_left h (rates R hx).1
      unfold c U; linarith only [m]
    _ ≤ _ := by
      rw [sum_add_distrib,transfer,← sum_add_distrib,mul_assoc c]
      apply mul_le_mul_of_nonneg_left _ (by unfold c; positivity)
      rw [mul_sum]; apply sum_le_sum; intro x hx
      rw [← add_mul,show U (X x) + D (X x) + U (X x) = 2 * U (X x) + D (X x) by ring]
      exact mul_le_mul_of_nonneg_right (rates R hx).2 (Even.pow_nonneg (even_two_mul n) _)

end
end GeodesicConsensus.Split
