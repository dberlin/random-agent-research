module
public import OrderedMass
public import TruncatedLoad
public import OptEntropy

@[expose] public section
namespace CriticalOverlap
noncomputable section
open Finset Real
open scoped Classical

variable {n : ℕ} (p : Source n) (m : Mask n)

/-- Log collision bound after discarding competitors whose peak exceeds the
true path's peak. The cost of discarding these competitors is at most one nat. -/
def orderedBound (x : Bits n) := log (∑ t : Time n, lowLoad p m x t)

private lemma sum_load_pos (x : Bits n) : 0 < ∑ t : Time n, lowLoad p m x t :=
  sum_pos (fun t _ => lowLoad_pos p m x t) univ_nonempty

section Family
variable {I : Type} [Fintype I] (f : I → Bits n → Bits n)

private lemma ordered_collision (h : Collision f) (x : Bits n) :
    (∑ i, lowerCell (mass p) (observe m (f i)) (peak p m) x * 2 ^ m.card) ≤
      (Fintype.card I : ℝ) * ∑ t : Time n, lowLoad p m x t := by
  simp only [lowerCell, lowLoad, mul_sum, sum_mul]
  rw [sum_comm, sum_comm (s := (univ : Finset (Time n)))]
  refine sum_le_sum fun y _ => ?_
  by_cases hy : peak p m y ≤ peak p m x
  · have hxy := mul_le_mul_of_nonneg_left (h m y x) (mass_pos p y).le
    simp only [hy, and_true, mul_sum, mul_ite, ite_mul, mul_zero, zero_mul, mul_one] at hxy ⊢
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hxy
  · simp [hy]

private lemma ordered_log (h : Collision f) (x : Bits n) :
    (∑ i, log (lowerCell (mass p) (observe m (f i)) (peak p m) x * 2 ^ m.card)) ≤
      (Fintype.card I : ℝ) * orderedBound p m x := by
  let b := ∑ t : Time n, lowLoad p m x t
  let a := fun i => lowerCell (mass p) (observe m (f i)) (peak p m) x * 2 ^ m.card
  have hb : 0 < b := sum_load_pos p m x
  have ha (i : I) : 0 < a i :=
    mul_pos (lowerCell_pos _ (mass_pos p) _ _ _) (by positivity)
  have ht (i : I) : log (a i) ≤ a i / b - 1 + log b := by
    have hi := log_le_sub_one_of_pos (div_pos (ha i) hb)
    rw [log_div (ha i).ne' hb.ne'] at hi
    linarith
  have hs : (∑ i, a i) / b ≤ Fintype.card I := (div_le_iff₀ hb).mpr (ordered_collision p m f h x)
  apply (sum_le_sum (s := univ) fun i _ => ht i).trans
  simp only [div_eq_mul_inv] at hs ⊢
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul]
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]
  change _ ≤ (Fintype.card I : ℝ) * log b
  linarith

private lemma discard_cost (g : Bits n → Bits n) :
    divergence p m g ≤ expect p (fun x =>
      log (lowerCell (mass p) (observe m g) (peak p m) x * 2 ^ m.card)) + 1 := by
  have h := lowerCell_log _ (mass_pos p) (observe m g) (peak p m)
  simp only [divergence, expect, log_mul (realized_pos p _ _).ne' (by positivity :
    (2 : ℝ)^m.card ≠ 0), log_mul (lowerCell_pos _ (mass_pos p) _ _ _).ne'
    (by positivity : (2 : ℝ)^m.card ≠ 0), mul_add, sum_add_distrib, mass_sum] at h ⊢
  linarith

private lemma ordered_average (h : Collision f) :
    ∑ i, divergence p m (f i) ≤ (Fintype.card I : ℝ) * (expect p (orderedBound p m) + 1) := by
  apply (sum_le_sum (s := univ) fun i _ => discard_cost p m (f i)).trans
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_add]
  apply add_le_add_left
  unfold expect
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_sum, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (ordered_log p m f h x) (mass_pos p x).le
end Family

/-- A single deterministic causal permutation achieves the peak-ordered bound,
including for masks with dependent coordinates. -/
theorem ordered_entropy (μ : Mask n → ℝ) (hμ : ∀ m, 0 ≤ μ m) (hn : ∑ m, μ m = 1) :
    bestKL p μ ≤ average μ (fun m => expect p (orderedBound p m)) + 1 := by
  obtain ⟨I,fi,ne,f,hf,h⟩ := family n
  let _ : Fintype I := fi
  let _ : Nonempty I := ne
  have hi (i : I) := (entropy_attained p μ).choose_spec.2 (f i) (hf i)
  apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < Fintype.card I by positivity)).mp
  calc
    _ = ∑ _i : I, bestKL p μ := by simp
    _ ≤ ∑ i, average μ (fun m => divergence p m (f i)) := sum_le_sum fun i _ => hi i
    _ ≤ ∑ m, μ m * ((Fintype.card I : ℝ) * (expect p (orderedBound p m) + 1)) := by
      unfold average
      rw [sum_comm]
      refine sum_le_sum fun m _ => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (ordered_average p m f h) (hμ m)
    _ = _ := by
      simp_rw [mul_left_comm (μ _) (Fintype.card I : ℝ)]
      rw [← mul_sum]
      simp only [average, mul_add, mul_one, sum_add_distrib, hn]

/-- Keeping the suffix survival factors explicit avoids paying for every possible
record time. This bound uses the residual height above each actual prefix. -/
theorem orderedBound_le (x : Bits n) :
    orderedBound p m x ≤ peak p m x + log (∑ t : Time n,
      exp (score p m x t - peak p m x) * belowProb p m t (peak p m x - score p m x t)) := by
  have h : (∑ t : Time n, lowLoad p m x t) ≤ exp (peak p m x) * ∑ t : Time n,
      exp (score p m x t - peak p m x) * belowProb p m t (peak p m x - score p m x t) := by
    rw [mul_sum]
    refine sum_le_sum fun t _ => (lowLoad_le p m x t).trans_eq ?_
    rw [← mul_assoc, ← exp_add, add_sub_cancel]
  have hp := (mul_pos_iff_of_pos_left (exp_pos _)).mp ((sum_load_pos p m x).trans_le h)
  apply (log_le_log (sum_load_pos p m x) h).trans_eq
  rw [log_mul (exp_pos _).ne' hp.ne', log_exp]

/-- The loss from replacing the logarithmic sum by the largest prefix is
controlled by a discounted count of visits near the maximum. -/
theorem entropy_visits (μ : Mask n → ℝ) (hμ : ∀ m, 0 ≤ μ m) (hn : ∑ m, μ m = 1) :
    bestKL p μ ≤ peakMean p μ + average μ (fun m => expect p (fun x =>
      ∑ t : Time n, exp ((score p m x t - peak p m x)/2))) := by
  have bound (a : Mask n) (x : Bits n) : orderedBound p a x + 1 ≤
      peak p a x + ∑ t : Time n, exp ((score p a x t - peak p a x)/2) := by
    let B := ∑ t : Time n, lowLoad p a x t
    have ht := log_le_sub_one_of_pos (div_pos (sum_load_pos p a x) (exp_pos (peak p a x)))
    rw [log_div (sum_load_pos p a x).ne' (exp_pos _).ne', log_exp] at ht
    have hu : B / exp (peak p a x) ≤ ∑ t : Time n, exp ((score p a x t - peak p a x)/2) := by
      rw [div_le_iff₀ (exp_pos _), sum_mul]
      refine sum_le_sum fun t _ => (lowLoad_le p a x t).trans ?_
      refine (mul_le_of_le_one_right (exp_pos _).le (belowProb_le_one p a t _)).trans ?_
      rw [← exp_add]
      exact exp_le_exp.mpr (by linarith only [score_le_peak p a x t])
    unfold B at hu
    unfold orderedBound
    linarith only [ht, hu]
  apply (ordered_entropy p μ hμ hn).trans
  have h (a : Mask n) := sum_le_sum (s := univ) fun x _ =>
    mul_le_mul_of_nonneg_left (bound a x) (mass_pos p x).le
  simp only [mul_add, mul_one, sum_add_distrib, mass_sum] at h
  have he := sum_le_sum (s := univ) fun a _ => mul_le_mul_of_nonneg_left (h a) (hμ a)
  simp only [mul_add, mul_one, sum_add_distrib, hn] at he
  exact he

end
end CriticalOverlap
