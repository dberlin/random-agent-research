module

public import Mathlib
public import AffineRestart

/-! The finite-divergence cut inequality for heterogeneous finite output alphabets. -/

@[expose] public section

namespace AffineMemory

open Finset

section Finite

variable {X : Type*} [Fintype X] {R P Q : X → ℝ}

/-- Shannon entropy in bits; zero masses contribute zero. -/
noncomputable def entropyBits (R : X → ℝ) : ℝ :=
  -(∑ x, R x * Real.log (R x)) / Real.log 2

/-- Finite KL in bits. This formula represents divergence only when `P` is
positive on the support of `R`, made explicit in the theorems below. -/
noncomputable def finiteKL (R P : X → ℝ) : ℝ :=
  (∑ x, R x * Real.log (R x / P x)) / Real.log 2

/-- Gibbs' inequality, including points where the first law vanishes. -/
theorem finiteKL_nonneg (hr : ∀ x, 0 ≤ R x) (sr : ∑ x, R x = 1)
    (hp : ∀ x, 0 ≤ P x) (sp : ∑ x, P x = 1)
    (hs : ∀ x, 0 < R x → 0 < P x) : 0 ≤ finiteKL R P := by
  refine div_nonneg ?_ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  calc
    (0 : ℝ) = ∑ x, (R x - P x) := by rw [sum_sub_distrib, sr, sp, sub_self]
    _ ≤ _ := by
      refine sum_le_sum fun x _ => ?_
      rcases (hr x).eq_or_lt with hz | hx
      · simpa [← hz] using hp x
      have hy := hs x hx
      have h := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos hy hx)) hx.le
      rw [mul_sub, mul_div_cancel₀ _ hx.ne', mul_one, Real.log_div hy.ne' hx.ne'] at h
      rw [Real.log_div hx.ne' hy.ne']
      linarith only [h]

theorem finiteKL_add_entropy (hr : ∀ x, 0 ≤ R x) (hs : ∀ x, 0 < R x → 0 < P x) :
    finiteKL R P + entropyBits R = -(∑ x, R x * Real.log (P x)) / Real.log 2 := by
  unfold finiteKL entropyBits
  rw [← add_div, ← sub_eq_add_neg, ← sum_sub_distrib, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rcases (hr x).eq_or_lt with hz | hx
  · simp [← hz]
  rw [Real.log_div hx.ne' (hs x hx).ne']
  ring

/-- Changing reference weights under pointwise domination costs at most `w` bits. -/
theorem finiteKL_le_of_domination (hr : ∀ x, 0 ≤ R x) (sr : ∑ x, R x = 1)
    (hs : ∀ x, 0 < R x → 0 < Q x) {w : ℕ}
    (hd : ∀ x, Q x ≤ (2 : ℝ) ^ w * P x) :
    finiteKL R P ≤ finiteKL R Q + w := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold finiteKL
  rw [div_le_iff₀ h2, add_mul, div_mul_cancel₀ _ h2.ne']
  have hsum : (∑ x, R x * (w * Real.log 2)) = w * Real.log 2 := by
    rw [← sum_mul, sr, one_mul]
  rw [← hsum, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rcases (hr x).eq_or_lt with hz | hx
  · simp [← hz]
  have hq := hs x hx
  have hpow : 0 < (2 : ℝ) ^ w := by positivity
  have hp := pos_of_mul_pos_right (hq.trans_le (hd x)) hpow.le
  have hlog := Real.log_le_log hq (hd x)
  rw [Real.log_mul hpow.ne' hp.ne', Real.log_pow] at hlog
  rw [Real.log_div hx.ne' hp.ne', Real.log_div hx.ne' hq.ne', ← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith only [hlog]) hx.le

end Finite

section Product

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {Z : ι → Type*} [∀ i, Fintype (Z i)]
  {R Q : (∀ i, Z i) → ℝ} {P : ∀ i, Z i → ℝ}

/-- Pushforward of the joint mass function along the `i`th projection. -/
noncomputable def marginal (R : (∀ i, Z i) → ℝ) (i : ι) (z : Z i) : ℝ := by
  classical
  exact ∑ y, if y i = z then R y else 0

theorem marginal_nonneg (hr : ∀ y, 0 ≤ R y) (i : ι) (z : Z i) :
    0 ≤ marginal R i z := by
  classical
  exact sum_nonneg fun y _ => ite_nonneg (hr y) le_rfl

theorem sum_marginal_mul (R : (∀ i, Z i) → ℝ) (i : ι) (f : Z i → ℝ) :
    ∑ z, marginal R i z * f z = ∑ y, R y * f (y i) := by
  classical
  simp only [marginal, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

theorem sum_marginal (sr : ∑ y, R y = 1) (i : ι) : ∑ z, marginal R i z = 1 := by
  simpa [sr] using sum_marginal_mul R i (fun _ => 1)

/-- Positive joint reference mass on the support implies the corresponding
support inclusion for each marginal, even when some factors have zeros. -/
theorem marginal_support (hr : ∀ y, 0 ≤ R y) (hp : ∀ i z, 0 ≤ P i z)
    (hs : ∀ y, 0 < R y → 0 < ∏ i, P i (y i))
    (i : ι) (z : Z i) (hz : 0 < marginal R i z) : 0 < P i z := by
  classical
  unfold marginal at hz
  obtain ⟨y, _, hy⟩ := exists_ne_zero_of_sum_ne_zero hz.ne'
  split at hy
  · rename_i he
    subst z
    exact (hp i (y i)).lt_of_ne
      (prod_ne_zero_iff.mp (hs y ((hr y).lt_of_ne hy.symm)).ne' i (mem_univ i)).symm
  · exact (hy rfl).elim

/-- Exact product expansion: the slack over total correlation is the sum of
the divergences of the actual coordinate marginals from the reference laws. -/
theorem finiteKL_product (hr : ∀ y, 0 ≤ R y)
    (hs : ∀ y, 0 < R y → 0 < ∏ i, P i (y i)) (hp : ∀ i z, 0 ≤ P i z) :
    finiteKL R (fun y => ∏ i, P i (y i)) + entropyBits R =
      ∑ i, (finiteKL (marginal R i) (P i) + entropyBits (marginal R i)) := by
  rw [finiteKL_add_entropy hr hs]
  have hm (i : ι) := finiteKL_add_entropy (marginal_nonneg hr i)
    (marginal_support hr hp hs i)
  simp_rw [hm, sum_marginal_mul]
  rw [← sum_div, sum_neg_distrib, sum_comm (s := univ) (t := univ)]
  congr 2
  refine sum_congr rfl fun y _ => ?_
  rcases (hr y).eq_or_lt with hz | hy
  · simp [← hz]
  rw [Real.log_prod (prod_ne_zero_iff.mp (hs y hy).ne'), mul_sum]

/-- Inequality (1), finite-divergence case. No normalization of the dominated
weights `Q` is needed, so in particular this holds for any output law. -/
theorem cut_entropy_inequality (hr : ∀ y, 0 ≤ R y) (sr : ∑ y, R y = 1)
    (hp : ∀ i z, 0 ≤ P i z) (sp : ∀ i, ∑ z, P i z = 1)
    (hs : ∀ y, 0 < R y → 0 < Q y) {w : ℕ}
    (hd : ∀ y, Q y ≤ (2 : ℝ) ^ w * ∏ i, P i (y i)) :
    (∑ i, entropyBits (marginal R i)) - entropyBits R - w ≤ finiteKL R Q := by
  have hs' (y) (hy : 0 < R y) : 0 < ∏ i, P i (y i) :=
    pos_of_mul_pos_right ((hs y hy).trans_le (hd y)) (by positivity)
  have hg : 0 ≤ ∑ i, finiteKL (marginal R i) (P i) :=
    sum_nonneg fun i _ => finiteKL_nonneg (marginal_nonneg hr i) (sum_marginal sr i)
      (hp i) (sp i) (marginal_support hr hp hs' i)
  have hprod := finiteKL_product hr hs' hp
  rw [sum_add_distrib] at hprod
  have hdom := finiteKL_le_of_domination (P := fun y => ∏ i, P i (y i)) hr sr hs hd
  linarith only [hprod, hg, hdom]

variable {A B : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, Fintype (B i)]

/-- Apply (1) directly to the path expansion, with uniform independent
restarts on the padded incoming alphabets. -/
theorem restart_entropy_inequality (K : ∀ i, A i → Z i → B i → ℝ)
    (incoming : ∀ i, (∀ j, B j) → A i) (hn : ∀ i u y t, 0 ≤ K i u y t)
    (hk : ∀ i u, ∑ y, ∑ t, K i u y t = 1) (w : ι → ℕ)
    (hw : ∀ i, Fintype.card (A i) = 2 ^ w i)
    (hr : ∀ y, 0 ≤ R y) (sr : ∑ y, R y = 1)
    (hs : ∀ y, 0 < R y → 0 < ∑ t : ∀ i, B i, ∏ i, K i (incoming i t) (y i) (t i)) :
    (∑ i, entropyBits (marginal R i)) - entropyBits R - ↑(∑ i, w i) ≤
      finiteKL R (fun y => ∑ t : ∀ i, B i, ∏ i, K i (incoming i t) (y i) (t i)) :=
  cut_entropy_inequality (P := fun i => restartedPart (K i)) hr sr
    (fun i => restartedPart_nonneg (hn i)) (fun i => sum_restartedPart (hk i)) hs
    (restart_bit_price K incoming hn w hw)

end Product

end AffineMemory

end
