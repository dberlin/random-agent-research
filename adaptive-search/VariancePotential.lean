module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The first-stage variance estimate in Theorem 4. The seed law is finite and the
query set of each seed is fixed independently of the input. -/

namespace AdaptiveSearch

open Finset

variable {ι σ : Type*} [DecidableEq ι] [Fintype σ]

/-- Expected payoff of the coordinates left in `U` after `m` independent draws.
Each draw uses the same seed probabilities `p`, including after an empty query. -/
noncomputable def iidUncovered (p : σ → ℝ) (Q : σ → Finset ι) (f : Finset ι → ℝ) :
    ℕ → Finset ι → ℝ
  | 0, U => f U
  | m + 1, U => ∑ s, p s * iidUncovered p Q f m (U \ Q s)

variable {p : σ → ℝ} {Q : σ → Finset ι} {w : ι → ℝ} {a h : ℝ}

/-- Only the inclusion probabilities of positive-weight coordinates matter. -/
theorem expected_new_weight_le (hw : ∀ i, 0 ≤ w i)
    (hload : ∀ i, 0 < w i → (∑ s, if i ∈ Q s then p s else 0) ≤ a) (U : Finset ι) :
    (∑ s, p s * ∑ i ∈ U ∩ Q s, w i) ≤ a * ∑ i ∈ U, w i := by
  calc
    _ = ∑ s, ∑ i ∈ U, (if i ∈ Q s then p s else 0) * w i := by
      refine sum_congr rfl fun s _ => ?_
      rw [← filter_mem_eq_inter, sum_filter, mul_sum]
      simp only [mul_ite, ite_mul, mul_zero, zero_mul]
    _ ≤ _ := by
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [← sum_mul]
      rcases (hw i).eq_or_lt with hi | hi
      · simp [← hi]
      · exact mul_le_mul_of_nonneg_right (hload i hi) hi.le

/-- The shifted reciprocal at the next state is bounded by an affine function
of the removed weight `δ`. At `u = 0` necessarily `δ = 0`. -/
private theorem reciprocal_step {u v δ : ℝ} (hv : 0 ≤ v) (hd : 0 ≤ δ)
    (hpart : v + δ = u) (hcap : δ ≤ h) (hu : 0 < u + h) :
    0 < v + h ∧ 1 / (v + h) ≤ (1 + δ / u) / (u + h) := by
  have hvh : 0 < v + h := by linarith
  refine ⟨hvh, (div_le_div_iff₀ hvh hu).2 ?_⟩
  rcases (show 0 ≤ u by linarith).eq_or_lt with hz | hp
  · rw [← hz, div_zero]
    linarith
  have hmul := mul_le_mul_of_nonneg_left (show u ≤ v + h by linarith) (div_nonneg hd hp.le)
  rw [div_mul_cancel₀ _ hp.ne'] at hmul
  linarith

/-- Iterate the reciprocal bound for any terminal payoff dominated by a multiple
of the shifted reciprocal. Requiring positivity only at the starting state also
allows `h = 0`: a supported draw then removes no weight. -/
theorem iidUncovered_le (hp : ∀ s, 0 ≤ p s) (hp1 : ∑ s, p s = 1)
    (hw : ∀ i, 0 ≤ w i) (ha : 0 ≤ a)
    (hcap : ∀ s, 0 < p s → (∑ i ∈ Q s, w i) ≤ h)
    (hload : ∀ i, 0 < w i → (∑ s, if i ∈ Q s then p s else 0) ≤ a)
    {f : Finset ι → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ U : Finset ι, 0 < (∑ i ∈ U, w i) + h → f U ≤ b / ((∑ i ∈ U, w i) + h))
    (m : ℕ) (U : Finset ι) (hu : 0 < (∑ i ∈ U, w i) + h) :
    iidUncovered p Q f m U ≤ b * (1 + a) ^ m / ((∑ i ∈ U, w i) + h) := by
  induction m generalizing U with
  | zero => simpa [iidUncovered] using hf U hu
  | succ m ih =>
    let u := ∑ i ∈ U, w i
    let δ := fun s => ∑ i ∈ U ∩ Q s, w i
    let c := b * (1 + a) ^ m
    have hc : 0 ≤ c := mul_nonneg hb (pow_nonneg (by linarith) _)
    have hmean : (∑ s, p s * (1 + δ s / u)) ≤ 1 + a := by
      simp only [mul_add, mul_one, sum_add_distrib, hp1, div_eq_mul_inv, ← mul_assoc, ← sum_mul]
      apply add_le_add_right
      rw [← div_eq_mul_inv]
      rcases (show 0 ≤ u from sum_nonneg fun i _ => hw i).eq_or_lt with hz | hpos
      · simpa [← hz] using ha
      · exact (div_le_iff₀ hpos).2 (expected_new_weight_le hw hload U)
    rw [iidUncovered, pow_succ, ← mul_assoc]
    calc
      _ ≤ ∑ s, p s * (c * ((1 + δ s / u) / (u + h))) := by
        refine sum_le_sum fun s _ => ?_
        rcases (hp s).eq_or_lt with hs | hs
        · simp [← hs]
        apply mul_le_mul_of_nonneg_left _ hs.le
        let v := ∑ i ∈ U \ Q s, w i
        have hpart : v + δ s = u := by
          simpa only [sdiff_inter_self_left] using
            (sum_sdiff (f := w) (inter_subset_left (s₁ := U) (s₂ := Q s)))
        have hδ : δ s ≤ h := (sum_le_sum_of_subset_of_nonneg inter_subset_right
          (fun i _ _ => hw i)).trans (hcap s hs)
        obtain ⟨hv, hstep⟩ := reciprocal_step (sum_nonneg fun i _ => hw i)
          (sum_nonneg fun i _ => hw i) hpart hδ hu
        refine (ih (U \ Q s) hv).trans ?_
        simpa only [← mul_div_assoc, mul_one] using mul_le_mul_of_nonneg_left hstep hc
      _ = c * (∑ s, p s * (1 + δ s / u)) / (u + h) := by
        simp only [div_eq_mul_inv, mul_sum, sum_mul]
        exact sum_congr rfl fun _ _ => by ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmean hc) hu.le

/-- Theorem 4, first-stage tail. The indicator is evaluated on the actual
uncovered set, starting from all coordinates. No positive lower bound on the
weights, the seed probabilities, `h`, or the number of draws is needed. -/
theorem uncovered_weight_tail [Fintype ι] (hp : ∀ s, 0 ≤ p s) (hp1 : ∑ s, p s = 1)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (ha : 0 ≤ a) (hh : 0 ≤ h)
    (hcap : ∀ s, 0 < p s → (∑ i ∈ Q s, w i) ≤ h)
    (hload : ∀ i, 0 < w i → (∑ s, if i ∈ Q s then p s else 0) ≤ a) (m : ℕ) :
    iidUncovered p Q (fun U => if (∑ i ∈ U, w i) ≤ h then 1 else 0) m univ ≤
      2 * h * Real.exp (m * a) := by
  have hb : 0 ≤ 2 * h := by linarith
  refine (iidUncovered_le hp hp1 hw ha hcap hload hb ?_ m univ (by rw [hw1]; linarith)).trans ?_
  · intro U hU
    split
    · exact (le_div_iff₀ hU).2 (by linarith)
    · exact div_nonneg hb hU.le
  · rw [hw1, Real.exp_nat_mul]
    have hpow := pow_le_pow_left₀ (show 0 ≤ 1 + a by linarith)
      (show 1 + a ≤ Real.exp a by linarith [Real.add_one_le_exp a]) m
    exact (div_le_self (mul_nonneg hb (pow_nonneg (by linarith) _)) (by linarith)).trans
      (mul_le_mul_of_nonneg_left hpow hb)

end AdaptiveSearch
