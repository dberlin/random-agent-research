module

public import LevelOne

/-! A discrete potential for random-order exposure. Instead of integrating over
all remaining dimensions, charge each increment to the loss of `phi` when a
uniformly chosen live coordinate is removed. -/

@[expose] public section
namespace LevelOne.Cov
open Finset Real
noncomputable section

abbrev ell (s : ℝ) := log (log (s + 16))

private theorem log_lower {s : ℝ} (hs : 0 ≤ s) : exp 1 < log (s + 16) := by
  have h := log_le_log (by norm_num : (0 : ℝ) < 2 ^ 4) (show (2 : ℝ)^4 ≤ s + 16 by linarith)
  rw [log_pow] at h
  norm_num at h
  linarith [exp_one_lt_d9, log_two_gt_d9]

theorem ell_one {s : ℝ} (hs : 0 ≤ s) : 1 ≤ ell s :=
  (Real.lt_log_iff_exp_lt (lt_trans (exp_pos _) (log_lower hs))).mpr (log_lower hs) |>.le

theorem ell_pos {s : ℝ} (hs : 0 ≤ s) : 0 < ell s := lt_of_lt_of_le zero_lt_one (ell_one hs)

private theorem log_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * (log y - log x) ≤ y - x := by
  have h := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne'] at h
  convert mul_le_mul_of_nonneg_left h hx.le using 1
  field_simp

private theorem ell_slope {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) :
    3 * s * (ell t - ell s) ≤ (t - s) * ell s := by
  have a := log_lower hs
  have b := log_lower (hs.trans ht)
  have p := lt_trans (exp_pos _) a
  have q := lt_trans (exp_pos _) b
  have d : 0 ≤ ell t - ell s := sub_nonneg.mpr
    (log_le_log p (log_le_log (by linarith) (by linarith)))
  have u : 3 * s ≤ (s + 16) * log (s + 16) := by
    rcases le_total s 16 with h | h
    · nlinarith [exp_one_gt_d9]
    · have l := log_le_log (by norm_num : (0 : ℝ) < 2 ^ 5)
        (show (2 : ℝ)^5 ≤ s + 16 by linarith)
      rw [log_pow] at l
      norm_num at l
      have : 3 ≤ log (s + 16) := by linarith [log_two_gt_d9]
      nlinarith
  calc
    _ ≤ (s + 16) * log (s + 16) * (ell t - ell s) := mul_le_mul_of_nonneg_right u d
    _ ≤ (s + 16) * (log (t + 16) - log (s + 16)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (log_tangent p q) (by linarith)
    _ ≤ t - s := by linarith [log_tangent (x := s + 16) (y := t + 16) (by linarith) (by linarith)]
    _ ≤ _ := le_mul_of_one_le_right (by linarith) (ell_one hs)

theorem phi_sq {s : ℝ} (hs : 0 ≤ s) : phi s ^ 2 = s / ell s :=
  Real.sq_sqrt (div_nonneg hs (ell_pos hs).le)

theorem phi_nn (s : ℝ) : 0 ≤ phi s := sqrt_nonneg _

/-- Secant estimate, including the empty live formula. -/
theorem phi_drop {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (t - s) * phi t ≤ 3 * t * (phi t - phi s) := by
  rcases (hs.trans hst).eq_or_lt with h | ht
  · have : s = 0 := by linarith
    simp [this, ← h]
  have ps := ell_pos hs
  have pt := ell_pos ht.le
  have hsq : 2 * (t - s) * phi t ^ 2 ≤ 3 * t * (phi t ^ 2 - phi s ^ 2) := by
    rw [phi_sq hs, phi_sq ht.le]
    field_simp
    linarith [ell_slope hs hst]
  have pp : 0 < phi t := Real.sqrt_pos.mpr (div_pos ht pt)
  apply le_of_mul_le_mul_right _ pp
  nlinarith only [hsq, mul_nonneg ht.le (sq_nonneg (phi t - phi s))]

theorem phi_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : phi s ≤ phi t := by
  rcases (hs.trans hst).eq_or_lt with h | ht
  · rw [show s = t by linarith]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
    ((mul_nonneg (sub_nonneg.mpr hst) (phi_nn t)).trans (phi_drop hs hst)) (by positivity))

variable {n : ℕ}

def live (f : Formula n) (S : Finset (Fin n)) : ℕ := ∑ i ∈ S, f.reads i

theorem live_univ (f : Formula n) : live f univ = f.leaves := by
  unfold live
  induction f with
  | lit i p => simp [Formula.reads, Formula.leaves]
  | conj a b ha hb | disj a b ha hb => simp [Formula.reads, Formula.leaves, sum_add_distrib, ha, hb]

theorem potential (f : Formula n) (S : Finset (Fin n)) :
    phi (live f S) ≤ ∑ i ∈ S, 3 * (phi (live f S) - phi (live f (S.erase i))) := by
  let t : ℝ := live f S
  have h (i : Fin n) (hi : i ∈ S) : (live f (S.erase i) : ℝ) + f.reads i = t := by
    dsimp only [t, live]
    exact_mod_cast sum_erase_add _ (fun j => f.reads j) hi
  by_cases ht : t = 0
  · have z : phi t = 0 := by simp [ht, phi]
    change phi t ≤ _
    apply z.le.trans
    exact sum_nonneg fun i hi => mul_nonneg (by norm_num)
      (sub_nonneg.mpr (phi_mono (by positivity) (show (live f (S.erase i) : ℝ) ≤ t by
        linarith [h i hi, Nat.cast_nonneg (α := ℝ) (f.reads i)])))
  have pos : 0 < t := lt_of_le_of_ne (by unfold t; positivity) (Ne.symm ht)
  apply le_of_mul_le_mul_left _ pos
  calc
    t * phi (live f S) = ∑ i ∈ S, (f.reads i : ℝ) * phi t := by
      rw [← sum_mul]; simp [t, live]
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      have he := h i hi
      have hi' : (live f (S.erase i) : ℝ) ≤ t := by
        linarith [Nat.cast_nonneg (α := ℝ) (f.reads i)]
      rw [show (f.reads i : ℝ) = t - live f (S.erase i) by linarith]
      change _ ≤ t * (3 * (phi t - _))
      linarith only [phi_drop (by positivity) hi']

/-- Inversion of the logarithmic correction used in the agreement bound. -/
theorem invert_phi {A M K : ℝ} (ha : 0 ≤ A) (hm : 0 ≤ M) (hk : 0 < K)
    (h : A ≤ K * phi M ^ 2) : 1 / (K * (1 + K)) * A * ell A ≤ M := by
  have p := ell_pos hm
  rw [phi_sq hm, ← mul_div_assoc, le_div_iff₀ p] at h
  have base := (le_mul_of_one_le_right ha (ell_one hm)).trans h
  have bound : ell A ≤ (1 + K) * ell M := by
    rcases le_total A M with hle | hle
    · have q : 0 < log (A + 16) := lt_trans (exp_pos _) (log_lower ha)
      exact (log_le_log q (log_le_log (by linarith) (by linarith))).trans
        (le_mul_of_one_le_left p.le (by linarith))
    · rcases hm.eq_or_lt with h0 | hp
      · have : A = M := by nlinarith
        rw [this]; exact le_mul_of_one_le_left p.le (by linarith)
      apply le_of_mul_le_mul_left _ hp
      linarith only [ell_slope hm hle, mul_le_mul_of_nonneg_right base p.le, mul_nonneg hm p.le,
        mul_nonneg (mul_nonneg hk.le hm) p.le]
  rw [one_div, mul_assoc, inv_mul_le_iff₀ (by positivity : 0 < K * (1 + K))]
  linarith only [mul_le_mul_of_nonneg_left bound ha, mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1 + K)]

end
end LevelOne.Cov
