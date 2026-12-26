module

public import LookupTelescope

@[expose] public section

namespace PrimeLookup

open scoped BigOperators

noncomputable section

/-- A contraction for each full block of `p` fair steps. -/
def lookupDecay (p t : ℕ) : ℝ := (1 - (1 / 2 : ℝ) ^ p) ^ (t / p)

/-- Uniform total gradient bound for predicates bounded by one. -/
def lookupGradientCap (p : ℕ) : ℝ := p * (2 : ℝ) ^ p

theorem lookupDecay_nonneg (p t : ℕ) : 0 ≤ lookupDecay p t :=
  pow_nonneg (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))) _

theorem lookupDecay_tendsto (p : ℕ) [NeZero p] :
    Filter.Tendsto (lookupDecay p) Filter.atTop (nhds 0) := by
  have hp := Nat.pos_of_ne_zero (NeZero.ne p)
  have h : Filter.Tendsto (fun t : ℕ => t / p) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop.2 fun n => Filter.eventually_atTop.2 ⟨n * p, fun t ht => ?_⟩
    exact (Nat.le_div_iff_mul_le hp).2 ht
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one
    (sub_nonneg.mpr (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := p)))
    (sub_lt_self _ (by positivity))).comp h

variable {p : ℕ}

theorem lookupStep_osc_le (f : ZMod p → ℝ) {A : ℝ} (h : ∀ x y, |f x - f y| ≤ A)
    (t : ℕ) (x y : ZMod p) : |lookupStep^[t] f x - lookupStep^[t] f y| ≤ A := by
  induction t generalizing x y with
  | zero => exact h x y
  | succ t ih =>
    rw [Function.iterate_succ_apply', lookupStep, lookupStep]
    exact abs_le.mpr (by
      obtain ⟨h₁, h₂⟩ := abs_le.mp (ih x y)
      obtain ⟨h₃, h₄⟩ := abs_le.mp (ih (x + 1) (y + 1))
      constructor <;> linarith)

/-- Pair the advance at `x` with the stay at `x + k + 1`. This closes one unit of
separation; the other pairing costs at most the original oscillation. -/
private theorem lookupStep_near (f : ZMod p → ℝ) {A : ℝ} (h : ∀ x y, |f x - f y| ≤ A)
    (n k : ℕ) (hk : k ≤ n) (x : ZMod p) :
    |lookupStep^[n] f x - lookupStep^[n] f (x + k)| ≤ (1 - (1 / 2 : ℝ) ^ n) * A := by
  induction n generalizing k x with
  | zero => simp [Nat.eq_zero_of_le_zero hk]
  | succ n ih =>
    cases k with
    | zero =>
      simp only [Nat.cast_zero, add_zero, sub_self, abs_zero]
      exact mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)))
        ((abs_nonneg _).trans (h x x))
    | succ k =>
      have hy : x + ((k + 1 : ℕ) : ZMod p) = x + 1 + k := by push_cast; abel
      rw [hy, Function.iterate_succ_apply', lookupStep, lookupStep, pow_succ]
      obtain ⟨h₁, h₂⟩ := abs_le.mp (ih k (Nat.le_of_succ_le_succ hk) (x + 1))
      obtain ⟨h₃, h₄⟩ := abs_le.mp (lookupStep_osc_le f h n x (x + 1 + k + 1))
      exact abs_le.mpr (by constructor <;> linarith)

variable [NeZero p]

/-- Every residue is at forward distance at most `p` from every other one. -/
theorem lookupStep_osc_decay (f : ZMod p → ℝ) {A : ℝ} (h : ∀ x y, |f x - f y| ≤ A)
    (t : ℕ) (x y : ZMod p) :
    |lookupStep^[t] f x - lookupStep^[t] f y| ≤ lookupDecay p t * A := by
  have hp := Nat.pos_of_ne_zero (NeZero.ne p)
  induction t using Nat.strong_induction_on generalizing x y with
  | ind t ih =>
    rcases lt_or_ge t p with ht | ht
    · simpa [lookupDecay, Nat.div_eq_of_lt ht] using lookupStep_osc_le f h t x y
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
    have h₁ := lookupStep_near (lookupStep^[m] f) (ih m (by omega)) p (y - x).val
      (ZMod.val_lt _).le x
    rw [ZMod.natCast_zmod_val, add_comm x (y - x), sub_add_cancel] at h₁
    rw [Function.iterate_add_apply, lookupDecay, Nat.add_div_left m hp, pow_succ', mul_assoc]
    exact h₁

theorem lookupStep_mean (f : ZMod p → ℝ) (t : ℕ) :
    (𝔼 x, lookupStep^[t] f x) = 𝔼 x, f x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h := Fintype.expect_equiv (Equiv.addRight (1 : ZMod p))
      (fun x => lookupStep^[t] f (x + 1)) (lookupStep^[t] f) (fun _ => rfl)
    simp only [Function.iterate_succ_apply', lookupStep, ← Finset.expect_div,
      Finset.expect_add_distrib, h, ih]
    ring

private theorem lookupOsc_norm (f : ZMod p → ℝ) (x y : ZMod p) :
    |f x - f y| ≤ 2 * ‖f‖ := by
  rw [two_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;>
    rw [← Real.norm_eq_abs] <;> exact norm_le_pi_norm _ _

/-- Uniform pointwise convergence to the residue average. -/
theorem lookupStep_sub_mean_le (f : ZMod p → ℝ) (t : ℕ) (x : ZMod p) :
    |lookupStep^[t] f x - 𝔼 y, f y| ≤ lookupDecay p t * (2 * ‖f‖) := by
  rw [← lookupStep_mean f t, ← Fintype.expect_const (ι := ZMod p) (lookupStep^[t] f x),
    ← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty
    fun y _ => lookupStep_osc_decay f (lookupOsc_norm f) t x y)

theorem lookupStep_norm_le (f : ZMod p → ℝ) (t : ℕ) :
    ‖lookupStep^[t] f‖ ≤ |𝔼 y, f y| + lookupDecay p t * (2 * ‖f‖) := by
  refine (pi_norm_le_iff_of_nonempty _).2 fun x => ?_
  rw [Real.norm_eq_abs, add_comm]
  simpa only [sub_zero] using (abs_sub_le (lookupStep^[t] f x) (𝔼 y, f y) 0).trans
    (add_le_add (lookupStep_sub_mean_le f t x) le_rfl)

theorem lookupGradient_norm_le (f : ZMod p → ℝ) (t : ℕ) :
    ‖lookupGradient (lookupStep^[t] f)‖ ≤ lookupDecay p t * ‖f‖ := by
  refine (pi_norm_le_iff_of_nonempty _).2 fun x => ?_
  rw [Real.norm_eq_abs, lookupGradient, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [lookupStep_osc_decay f (lookupOsc_norm f) t (x + 1) x]

/-- Shifting the partial sum by `p` multiplies the tail by the block contraction. -/
theorem lookupDecay_sum_le (p : ℕ) [NeZero p] (t : ℕ) :
    ∑ j ∈ Finset.range t, lookupDecay p j ≤ lookupGradientCap p := by
  have hp := Nat.pos_of_ne_zero (NeZero.ne p)
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := lookupDecay p)
    (Finset.range_mono (Nat.le_add_left t p)) (fun j _ _ => lookupDecay_nonneg p j)
  have hbase : ∑ j ∈ Finset.range p, lookupDecay p j = p := by
    calc
      _ = ∑ _j ∈ Finset.range p, (1 : ℝ) := Finset.sum_congr rfl fun j hj => by
        simp [lookupDecay, Nat.div_eq_of_lt (Finset.mem_range.mp hj)]
      _ = p := by simp
  have hshift (j : ℕ) : lookupDecay p (p + j) =
      (1 - (1 / 2 : ℝ) ^ p) * lookupDecay p j := by
    rw [lookupDecay, Nat.add_div_left j hp, pow_succ', lookupDecay]
  rw [Finset.sum_range_add, hbase] at h
  simp only [hshift, ← Finset.mul_sum, one_div, inv_pow] at h
  rw [lookupGradientCap, ← div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ p), div_eq_mul_inv]
  linarith

/-- Total gradient cost, independent of the number of selected addresses. -/
theorem lookupGradient_sum_le (f : ZMod p → ℝ) (t : ℕ) :
    ∑ j ∈ Finset.range t, ‖lookupGradient (lookupStep^[j] f)‖ ≤ lookupGradientCap p * ‖f‖ := by
  refine (Finset.sum_le_sum fun j _ => lookupGradient_norm_le f j).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (lookupDecay_sum_le p t) (norm_nonneg _)

/-- The telescope cost for a sign predicate with nonnegative uniform row bound `R`. -/
theorem lookupMix_le (f : ZMod p → ℝ) (hf : ∀ x, |f x| = 1) (t : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ‖lookupStep^[t] f‖ + (∑ j ∈ Finset.range t, ‖lookupGradient (lookupStep^[j] f)‖) * R ≤
      |𝔼 x, f x| + 2 * lookupDecay p t + lookupGradientCap p * R := by
  have hnorm : ‖f‖ = 1 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonempty _).2 fun x => ?_) ?_
    · rw [Real.norm_eq_abs, hf]
    · simpa only [Real.norm_eq_abs, hf] using norm_le_pi_norm f 0
  have hstep := lookupStep_norm_le f t
  have hgrad := lookupGradient_sum_le f t
  rw [hnorm, mul_one, mul_comm (lookupDecay p t)] at hstep
  rw [hnorm, mul_one] at hgrad
  exact add_le_add hstep (mul_le_mul_of_nonneg_right hgrad hR)

end

end PrimeLookup
