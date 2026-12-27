module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-!
# Finite estimates for threshold counting

Candidate indices distinguish occurrences. `Greedy` records a run by its natural
multiplicities, allowing every minimizing tie choice. Only the true kernel must
be a Gram matrix. `simultaneous_compression` restores arbitrary common unread
factors after selection. `threshold_transfer` compares exact indicator means,
not just the means of their approximants.
-/

namespace ThresholdCounting
noncomputable section
open Finset
open scoped RealInnerProductSpace

variable {P U Y : Type*} [Fintype P] [Fintype U] [Fintype Y]

/-- The first argument is the vector on the row index. -/
def pair (K : P → P → ℝ) (a b : P → ℝ) : ℝ :=
  ∑ q, b q * ∑ p, a p * K p q

def score (K : P → P → ℝ) (a : P → ℝ) (q : P) : ℝ :=
  2 * (∑ p, a p * K p q) + K q q

def residual (w : P → ℝ) (c : P → ℕ) (n : ℕ) (p : P) : ℝ := c p - (n : ℝ) * w p

private lemma pair_comm {K : P → P → ℝ} (hs : ∀ p q, K p q = K q p) (a b : P → ℝ) :
    pair K a b = pair K b a := by
  simp only [pair, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  rw [hs p q]; ring

private lemma pair_add {K : P → P → ℝ} (hs : ∀ p q, K p q = K q p) (a b : P → ℝ) :
    pair K (a + b) (a + b) = pair K a a + 2 * pair K a b + pair K b b := by
  have h (x y z : P → ℝ) : pair K (x + y) z = pair K x z + pair K y z := by
    simp only [pair, Pi.add_apply, add_mul, sum_add_distrib, mul_add]
  rw [h, pair_comm hs a (a + b), pair_comm hs b (a + b), h, h, pair_comm hs b a]
  ring

/-- Entrywise Gram errors accumulate against the *pre-draw* counts and the
*post-draw* target. No spectral or positivity condition on `K'` is needed. -/
theorem score_error {K K' : P → P → ℝ} {w : P → ℝ} {c : P → ℕ} {n : ℕ} {γ : ℝ}
    (hw : ∀ p, 0 ≤ w p) (hw1 : ∑ p, w p = 1) (hc : ∑ p, c p = n)
    (hγ : 0 ≤ γ) (he : ∀ p q, |K' p q - K p q| ≤ γ) (q : P) :
    |score K' (residual w c (n + 1)) q - score K (residual w c (n + 1)) q| ≤
      (4 * ((n : ℝ) + 1) - 1) * γ := by
  let a := residual w c (n + 1)
  have hl : ∑ p, |a p| ≤ (n : ℝ) + (n + 1 : ℝ) := by
    calc
      _ ≤ ∑ p, ((c p : ℝ) + ((n : ℝ) + 1) * w p) := by
        refine sum_le_sum fun p _ => ?_
        have hp := hw p
        simp only [a, residual, Nat.cast_add, Nat.cast_one]
        exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (by positivity : 0 ≤ (c p : ℝ)),
          abs_of_nonneg (by positivity : 0 ≤ ((n : ℝ) + 1) * w p)])
      _ = _ := by rw [sum_add_distrib, ← Nat.cast_sum, hc, ← mul_sum, hw1, mul_one]
  have hrow : |∑ p, a p * (K' p q - K p q)| ≤ ((n : ℝ) + (n + 1 : ℝ)) * γ := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_right hl hγ)
    rw [sum_mul]
    exact sum_le_sum fun p _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (he p q) (abs_nonneg _)
  change |score K' a q - score K a q| ≤ _
  have hid : score K' a q - score K a q =
      2 * (∑ p, a p * (K' p q - K p q)) + (K' q q - K q q) := by
    simp only [score, mul_sub, sum_sub_distrib]; ring
  rw [hid]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  linarith only [hrow, he q q]

section Greedy
variable [DecidableEq P]

/-- All runs of the finite comparison rule, with replacement. -/
inductive Greedy (K' : P → P → ℝ) (w : P → ℝ) : ℕ → (P → ℕ) → Prop
  | start : Greedy K' w 0 0
  | draw {n : ℕ} {c : P → ℕ} (run : Greedy K' w n c) (q : P)
      (best : ∀ p, score K' (residual w c (n + 1)) q ≤ score K' (residual w c (n + 1)) p) :
      Greedy K' w (n + 1) (fun p => c p + if p = q then 1 else 0)

theorem greedy_exists [Nonempty P] (K' : P → P → ℝ) (w : P → ℝ) (m : ℕ) :
    ∃ c, Greedy K' w m c := by
  induction m with
  | zero => exact ⟨_, .start⟩
  | succ n ih =>
    obtain ⟨c, run⟩ := ih
    obtain ⟨q, _, best⟩ := exists_min_image univ (score K' (residual w c (n + 1))) univ_nonempty
    exact ⟨_, .draw run q (fun p => best p (mem_univ _))⟩

/-- In the true geometry, the preferred draw costs at most the mean diagonal
plus twice the entrywise score allowance. The mean vector's energy is saved. -/
private lemma draw_bound {K : P → P → ℝ} {a w : P → ℝ} {q : P} {e : ℝ}
    (hw : ∀ p, 0 ≤ w p) (hw1 : ∑ p, w p = 1) (hs : ∀ p r, K p r = K r p)
    (hd : ∀ p, K p p ≤ 1) (hp : 0 ≤ pair K w w)
    (h : ∀ p, score K a q ≤ score K a p + e) :
    pair K (a + fun p => if p = q then 1 else 0) (a + fun p => if p = q then 1 else 0) ≤
      pair K (a + w) (a + w) + 1 + e := by
  have havg : score K a q ≤ 2 * pair K a w + (1 + e) := by
    calc
      _ = ∑ p, w p * score K a q := by rw [← sum_mul, hw1, one_mul]
      _ ≤ ∑ p, (2 * (w p * ∑ r, a r * K r p) + w p * (1 + e)) := by
        refine sum_le_sum fun p _ => ?_
        rw [show 2 * (w p * ∑ r, a r * K r p) + w p * (1 + e) =
          w p * (2 * (∑ r, a r * K r p) + 1 + e) by ring]
        apply mul_le_mul_of_nonneg_left _ (hw p)
        exact (h p).trans (add_le_add_left (add_le_add_right (hd p) _) _)
      _ = _ := by rw [sum_add_distrib, ← mul_sum, ← sum_mul, hw1, one_mul]; rfl
  rw [pair_add hs, pair_add hs a w]
  have hone : 2 * pair K a (fun p => if p = q then 1 else 0) +
      pair K (fun p => if p = q then 1 else 0) (fun p => if p = q then 1 else 0) = score K a q := by
    simp [pair, score]
  linarith only [hone, hp, havg]

/-- A single panel for all coordinates of a Gram representation. This is the
unnormalized bound, so the estimate also applies to the empty prefix. -/
theorem greedy_energy {K K' : P → P → ℝ} {w : P → ℝ} {c : P → ℕ} {m : ℕ} {γ : ℝ}
    (hw : ∀ p, 0 ≤ w p) (hw1 : ∑ p, w p = 1) (hs : ∀ p q, K p q = K q p)
    (hd : ∀ p, K p p ≤ 1) (hp : 0 ≤ pair K w w)
    (hγ : 0 ≤ γ) (he : ∀ p q, |K' p q - K p q| ≤ γ) (run : Greedy K' w m c) :
    (∑ p, c p) = m ∧
      pair K (residual w c m) (residual w c m) ≤ (m : ℝ) + 8 * (m : ℝ) ^ 2 * γ := by
  induction run with
  | start => simp [residual, pair]
  | @draw n c _ q best ih =>
    refine ⟨by simp [sum_add_distrib, ih.1], ?_⟩
    let a := residual w c (n + 1)
    have hbest (p : P) : score K a q ≤ score K a p + 8 * ((n : ℝ) + 1) * γ := by
      have herr := score_error hw hw1 ih.1 hγ he
      dsimp [a]
      linarith only [best p, (abs_le.mp (herr p)).2, (abs_le.mp (herr q)).1, hγ]
    have step := draw_bound hw hw1 hs hd hp hbest
    have prev : a + w = residual w c n := by
      ext p; simp [a, residual]; ring
    have next : residual w (fun p => c p + if p = q then 1 else 0) (n + 1) =
        a + fun p => if p = q then 1 else 0 := by
      ext p
      by_cases h : p = q <;> simp [h, a, residual]
      ring
    rw [prev] at step
    rw [next, Nat.cast_add, Nat.cast_one]
    linarith only [step, ih.2, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hγ]

end Greedy

/-- Finite complex linear combination with real weights (which may be signed). -/
def mix (w : P → ℝ) (z : P → ℂ) : ℂ := ∑ p, w p • z p

/-- The suffix law is `μ`; tests are averaged uniformly. The real inner product
on complex numbers is the real part of the conjugated product. -/
def gram (μ : Y → ℝ) (f : P → U → Y → ℂ) (p q : P) : ℝ :=
  ∑ u, ∑ y, μ y / Fintype.card U * ⟪f p u y, f q u y⟫

private lemma pair_sum {I : Type*} [Fintype I] (K : I → P → P → ℝ) (a : P → ℝ) :
    pair (fun p q => ∑ i, K i p q) a a = ∑ i, pair (K i) a a := by
  simp only [pair, mul_sum]
  rw [sum_comm (f := fun i q => ∑ p, a q * (a p * K i p q))]
  exact sum_congr rfl fun q _ => sum_comm

/-- Exact simultaneous energy identity, including imaginary discrepancies. -/
theorem gram_energy (μ : Y → ℝ) (f : P → U → Y → ℂ) (a : P → ℝ) :
    pair (gram μ f) a a = ∑ u, ∑ y, μ y / Fintype.card U * ‖mix a (fun p => f p u y)‖ ^ 2 := by
  unfold gram
  rw [pair_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [pair_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← real_inner_self_eq_norm_sq]
  simp only [mix, inner_sum, real_inner_smul_right, sum_inner, real_inner_smul_left, pair, mul_sum]
  exact sum_congr rfl fun q _ => sum_congr rfl fun p _ => by ring

omit [Fintype P] in
/-- The child calls approximate complex expectations before taking real parts.
Uniform averaging passes their common error to each matrix entry. -/
theorem gram_accuracy [Nonempty U] (μ : Y → ℝ) (f : P → U → Y → ℂ)
    (est : P → P → U → ℂ) {γ : ℝ}
    (h : ∀ p q u, ‖est p q u - mix μ (fun y => f q u y * star (f p u y))‖ ≤ γ) (p q : P) :
    |(∑ u, (est p q u).re) / Fintype.card U - gram μ f p q| ≤ γ := by
  have hU : 0 < (Fintype.card U : ℝ) := by exact_mod_cast Fintype.card_pos
  have heq : gram μ f p q =
      (∑ u, (mix μ (fun y => f q u y * star (f p u y))).re) / Fintype.card U := by
    simp only [gram, mix, Complex.re_sum, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, sum_div, div_mul_eq_mul_div, Complex.inner]
    rfl
  rw [heq, ← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos hU, div_le_iff₀ hU]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hu (u : U) : |(est p q u).re - (mix μ (fun y => f q u y * star (f p u y))).re| ≤ γ :=
    (Complex.abs_re_le_norm _).trans (h p q u)
  simpa [mul_comm] using (sum_le_card_nsmul univ _ γ (fun u _ => hu u))

omit [Fintype P] in
private lemma gram_diagonal [Nonempty U] {μ : Y → ℝ} {f : P → U → Y → ℂ}
    (hμ : ∀ y, 0 ≤ μ y) (hμ1 : ∑ y, μ y = 1) (hf : ∀ p u y, ‖f p u y‖ ≤ 1) (p : P) :
    gram μ f p p ≤ 1 := by
  have hU : 0 < (Fintype.card U : ℝ) := by exact_mod_cast Fintype.card_pos
  calc
    _ ≤ ∑ _u : U, ∑ y, μ y / Fintype.card U := by
      refine sum_le_sum fun u _ => sum_le_sum fun y _ => ?_
      rw [real_inner_self_eq_norm_sq]
      exact mul_le_of_le_one_right (div_nonneg (hμ y) hU.le)
        (pow_le_one₀ (norm_nonneg _) (hf p u y))
    _ = 1 := by simp [← sum_div, hμ1, hU.ne']

private lemma norm_mix_le {μ : Y → ℝ} (hμ : ∀ y, 0 ≤ μ y) (z : Y → ℂ) :
    ‖mix μ z‖ ≤ ∑ y, μ y * ‖z y‖ := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hμ y)]

/-- A weighted second moment controls the mean after restoring a common
contraction, including zeros. This uses no division by the omitted factor. -/
theorem restore_contraction {μ : Y → ℝ} (hμ : ∀ y, 0 ≤ μ y) (hμ1 : ∑ y, μ y = 1)
    (z g : Y → ℂ) (hg : ∀ y, ‖g y‖ ≤ 1) :
    ‖mix μ (fun y => z y * g y)‖ ^ 2 ≤ ∑ y, μ y * ‖z y‖ ^ 2 := by
  let t := ∑ y, μ y * ‖z y‖
  have ht : ‖mix μ (fun y => z y * g y)‖ ≤ t := by
    refine (norm_mix_le hμ _).trans (sum_le_sum fun y _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _) (hg y)) (hμ y)
  refine (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans ?_
  have hv : 0 ≤ ∑ y, (μ y * ‖z y‖ ^ 2 - 2 * t * (μ y * ‖z y‖) + t ^ 2 * μ y) := by
    refine sum_nonneg fun y _ => ?_
    convert mul_nonneg (hμ y) (sq_nonneg (‖z y‖ - t)) using 1
    ring
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hμ1] at hv
  change 0 ≤ _ - 2 * t * t + t ^ 2 * 1 at hv
  linarith only [hv]

/-- Error allocation for one of `v` prefix steps, written with `δ = ρ / v`.
`H` is the number of tests. -/
theorem compression_budget {H m γ δ : ℝ} (hm : 0 < m)
    (hsize : 4 * H ≤ m * δ ^ 2) (hprec : 16 * H * γ ≤ δ ^ 2) :
    H * (m + 8 * m ^ 2 * γ) ≤ (δ * m) ^ 2 := by
  linarith only [mul_le_mul_of_nonneg_left hsize hm.le,
    mul_le_mul_of_nonneg_left hprec (sq_nonneg m), sq_nonneg (δ * m)]

/-- Multiplicities over candidate occurrences give the uniform law of the panel. -/
def empirical (c : P → ℕ) (m : ℕ) (p : P) : ℝ := (c p : ℝ) / m

theorem empirical_mass {c : P → ℕ} {m : ℕ} (hm : 0 < m) (hc : ∑ p, c p = m) :
    ∑ p, empirical c m p = 1 := by
  unfold empirical
  rw [← sum_div, ← Nat.cast_sum, hc, div_self (by positivity)]

private lemma centered_mean (μ : Y → ℝ) (w : P → ℝ) (c : P → ℕ) {m : ℕ}
    (hm : 0 < m) (z : P → Y → ℂ) (g : Y → ℂ) :
    ‖mix (empirical c m) (fun p => mix μ (fun y => z p y * g y)) -
      mix w (fun p => mix μ (fun y => z p y * g y))‖ =
    ‖mix μ (fun y => mix (residual w c m) (fun p => z p y) * g y)‖ / m := by
  have h (p : P) : empirical c m p - w p = (m : ℝ)⁻¹ * residual w c m p := by
    have hne : (m : ℝ) ≠ 0 := by positivity
    simp only [empirical, residual, mul_sub, ← mul_assoc, inv_mul_cancel₀ hne, one_mul,
      div_eq_inv_mul]
  rw [div_eq_inv_mul, ← abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m : 0 ≤ (m : ℝ))),
    ← Real.norm_eq_abs, ← norm_smul]
  congr 1
  unfold mix
  rw [← sum_sub_distrib]
  simp only [← sub_smul, h, mul_smul]
  simp only [smul_sum, sum_mul, smul_mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [smul_comm (residual _ _ _ _) (μ _)]

/-- Every sequence of minimizing draws controls every test and every common
suffix contraction, including for a nonsymmetric approximate kernel. -/
theorem Greedy.compress [DecidableEq P] [Nonempty U]
    {w : P → ℝ} {μ : Y → ℝ} {f : P → U → Y → ℂ} {K' : P → P → ℝ}
    {m : ℕ} {γ δ : ℝ} (hw : ∀ p, 0 ≤ w p) (hw1 : ∑ p, w p = 1)
    (hμ : ∀ y, 0 ≤ μ y) (hμ1 : ∑ y, μ y = 1) (hf : ∀ p u y, ‖f p u y‖ ≤ 1)
    (hγ : 0 ≤ γ) (he : ∀ p q, |K' p q - gram μ f p q| ≤ γ)
    (hm : 0 < m) (hδ : 0 ≤ δ) (hsize : 4 * (Fintype.card U : ℝ) ≤ m * δ ^ 2)
    (hprec : 16 * (Fintype.card U : ℝ) * γ ≤ δ ^ 2) {c : P → ℕ} (run : Greedy K' w m c) :
    (∑ p, c p) = m ∧ ∀ u : U, ∀ g : Y → ℂ, (∀ y, ‖g y‖ ≤ 1) →
      ‖mix (empirical c m) (fun p => mix μ (fun y => f p u y * g y)) -
        mix w (fun p => mix μ (fun y => f p u y * g y))‖ ≤ δ := by
  have hs (p q : P) : gram μ f p q = gram μ f q p := by
    refine sum_congr rfl fun u _ => sum_congr rfl fun y _ => ?_
    rw [real_inner_comm]
  have hp : 0 ≤ pair (gram μ f) w w := by
    rw [gram_energy]
    exact sum_nonneg fun _ _ => sum_nonneg fun y _ =>
      mul_nonneg (div_nonneg (hμ y) (Nat.cast_nonneg _)) (sq_nonneg _)
  obtain ⟨hc, energy⟩ := greedy_energy hw hw1 hs (gram_diagonal hμ hμ1 hf) hp hγ he run
  refine ⟨hc, fun u g hg => ?_⟩
  have hU : 0 < (Fintype.card U : ℝ) := by exact_mod_cast Fintype.card_pos
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  let z := fun y => mix (residual w c m) (fun p => f p u y)
  rw [gram_energy] at energy
  have hu : ∑ y, μ y / Fintype.card U * ‖z y‖ ^ 2 ≤ (m : ℝ) + 8 * (m : ℝ) ^ 2 * γ := by
    refine le_trans ?_ energy
    exact single_le_sum (f := fun v : U => ∑ y, μ y / Fintype.card U *
      ‖mix (residual w c m) (fun p => f p v y)‖ ^ 2)
      (fun _ _ => sum_nonneg fun y _ =>
        mul_nonneg (div_nonneg (hμ y) hU.le) (sq_nonneg _)) (mem_univ u)
  have hz : (∑ y, μ y * ‖z y‖ ^ 2) / Fintype.card U ≤ (m : ℝ) + 8 * (m : ℝ) ^ 2 * γ := by
    simpa only [sum_div, div_mul_eq_mul_div] using hu
  have hsq := (restore_contraction hμ hμ1 z g hg).trans ((div_le_iff₀ hU).mp hz)
  rw [mul_comm _ (Fintype.card U : ℝ)] at hsq
  have hfin := hsq.trans (compression_budget hm' hsize hprec)
  rw [centered_mean μ w c hm (fun p => f p u) g]
  exact (div_le_iff₀ hm').mpr (le_of_sq_le_sq hfin (mul_nonneg hδ hm'.le))

/-- One greedy panel controls *every* test and even every common suffix
contraction. Both means use the original suffix law. -/
theorem simultaneous_compression [DecidableEq P] [Nonempty P] [Nonempty U]
    {w : P → ℝ} {μ : Y → ℝ} {f : P → U → Y → ℂ} {K' : P → P → ℝ}
    {m : ℕ} {γ δ : ℝ} (hw : ∀ p, 0 ≤ w p) (hw1 : ∑ p, w p = 1)
    (hμ : ∀ y, 0 ≤ μ y) (hμ1 : ∑ y, μ y = 1) (hf : ∀ p u y, ‖f p u y‖ ≤ 1)
    (hγ : 0 ≤ γ) (he : ∀ p q, |K' p q - gram μ f p q| ≤ γ)
    (hm : 0 < m) (hδ : 0 ≤ δ) (hsize : 4 * (Fintype.card U : ℝ) ≤ m * δ ^ 2)
    (hprec : 16 * (Fintype.card U : ℝ) * γ ≤ δ ^ 2) :
    ∃ c, Greedy K' w m c ∧ (∑ p, c p) = m ∧ ∀ u : U, ∀ g : Y → ℂ, (∀ y, ‖g y‖ ≤ 1) →
      ‖mix (empirical c m) (fun p => mix μ (fun y => f p u y * g y)) -
        mix w (fun p => mix μ (fun y => f p u y * g y))‖ ≤ δ := by
  obtain ⟨c, run⟩ := greedy_exists K' w m
  exact ⟨c, run, run.compress hw hw1 hμ hμ1 hf hγ he hm hδ hsize hprec⟩

/-- Multiplying depth-dependent costs sums the doubling exponents. -/
theorem depth_cost (B C d : ℕ) (hB : 1 ≤ B) :
    (∏ j ∈ range (d + 1), B ^ (C * 2 ^ j)) ≤ B ^ (C * 2 ^ (d + 1)) := by
  rw [prod_pow_eq_pow_sum]
  apply Nat.pow_le_pow_right hB
  induction d with
  | zero => simp; omega
  | succ d ih => rw [sum_range_succ, pow_succ 2 (d + 1), ← mul_assoc]; omega

/-- The half-open interval includes ties. A strict margin to the half-period
excludes either representative of the ambiguous endpoint. -/
theorem halfPeriod_iff (s B : ℤ) (h : |s| < B) : s % (2 * B) < B ↔ 0 ≤ s := by
  obtain ⟨h₁, h₂⟩ := abs_lt.mp h
  by_cases hs : 0 ≤ s
  · rw [Int.emod_eq_of_lt hs (by omega)]
    exact iff_of_true h₂ hs
  · have hmod : (s + 2 * B) % (2 * B) = s % (2 * B) := by rw [Int.add_emod]; simp
    rw [← hmod, Int.emod_eq_of_lt (by omega) (by omega)]
    omega

/-- A chain of per-coordinate comparisons does not require independent errors. -/
theorem telescope (z : ℕ → ℂ) (v : ℕ) {δ : ℝ}
    (h : ∀ i < v, ‖z (i + 1) - z i‖ ≤ δ) : ‖z v - z 0‖ ≤ v * δ := by
  rw [← sum_range_sub]
  refine (norm_sum_le _ _).trans ?_
  simpa using sum_le_card_nsmul (range v) _ δ (fun i hi => h i (mem_range.mp hi))

/-- Rounding a product of contractions loses at most the sum of the individual
phase errors, including the empty product. -/
theorem product_error {I : Type*} (s : Finset I) (f g : I → ℂ)
    (hf : ∀ i, ‖f i‖ ≤ 1) (hg : ∀ i, ‖g i‖ ≤ 1) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ ∑ i ∈ s, ‖f i - g i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, sum_insert hi]
    have hp : ‖∏ j ∈ s, f j‖ ≤ 1 := by
      rw [norm_prod]
      exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => hf j)
    rw [show f i * (∏ j ∈ s, f j) - g i * ∏ j ∈ s, g j =
        (f i - g i) * (∏ j ∈ s, f j) + g i * ((∏ j ∈ s, f j) - ∏ j ∈ s, g j) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hp)
      ((mul_le_of_le_one_left (norm_nonneg _) (hg i)).trans ih)

private lemma avg_error {w : P → ℝ} (hw : ∀ p, 0 ≤ w p) (hw1 : ∑ p, w p = 1)
    {f g : P → ℂ} {δ : ℝ} (h : ∀ p, ‖f p - g p‖ ≤ δ) :
    ‖mix w f - mix w g‖ ≤ δ := by
  have e : mix w f - mix w g = mix w (fun p => f p - g p) := by
    simp only [mix, smul_sub, sum_sub_distrib]
  rw [e]
  refine (norm_mix_le hw _).trans ?_
  calc
    _ ≤ ∑ p, w p * δ := sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (h p) (hw p)
    _ = δ := by rw [← sum_mul, hw1, one_mul]

private lemma mix_expansion (w : P → ℝ) (a : U → ℂ) (F : U → P → ℂ) :
    mix w (fun p => ∑ u, a u * F u p) = ∑ u, a u * mix w (F u) := by
  simp only [mix, smul_sum, mul_sum, mul_smul_comm]
  rw [sum_comm]

/-- Integrate one pointwise expansion under two finite laws. The extra `δ`
pays for evaluating the actual predicate on the selected words. -/
theorem expansion_transfer {w w' : P → ℝ} {a : U → ℂ} {F : U → P → ℂ}
    {t : P → ℂ} {A δ ρ : ℝ} (hw : ∀ p, 0 ≤ w p) (hw1 : ∑ p, w p = 1)
    (hw' : ∀ p, 0 ≤ w' p) (hw'1 : ∑ p, w' p = 1) (hρ : 0 ≤ ρ)
    (ha : ∑ u, ‖a u‖ ≤ A) (ht : ∀ p, ‖t p - ∑ u, a u * F u p‖ ≤ δ)
    (hF : ∀ u, ‖mix w' (F u) - mix w (F u)‖ ≤ ρ) :
    ‖mix w' t - mix w t‖ ≤ 2 * δ + A * ρ := by
  let b := fun p => ∑ u, a u * F u p
  have hb : ‖mix w' b - mix w b‖ ≤ A * ρ := by
    unfold b
    rw [mix_expansion, mix_expansion, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right ha hρ))
    rw [sum_mul]
    refine sum_le_sum fun u _ => ?_
    rw [← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left (hF u) (norm_nonneg _)
  have h1 : ‖mix w' t - mix w' b‖ ≤ δ := avg_error hw' hw'1 ht
  have h2 : ‖mix w b - mix w t‖ ≤ δ := by rw [norm_sub_rev]; exact avg_error hw hw1 ht
  have h3 := norm_sub_le_norm_sub_add_norm_sub (mix w' t) (mix w' b) (mix w t)
  have h4 := norm_sub_le_norm_sub_add_norm_sub (mix w' b) (mix w b) (mix w t)
  linarith only [h1, h2, hb, h3, h4]

/-- Half-grid approximation implies additive accuracy on the original integer
comparison, with no restriction on the mass at zero. -/
theorem threshold_transfer {w w' : P → ℝ} {a : U → ℂ} {F : U → P → ℂ}
    {s : P → ℤ} {B : ℤ} {A ε : ℝ} (hw : ∀ p, 0 ≤ w p) (hw1 : ∑ p, w p = 1)
    (hw' : ∀ p, 0 ≤ w' p) (hw'1 : ∑ p, w' p = 1) (hA : 0 < A) (hε : 0 ≤ ε)
    (hs : ∀ p, |s p| < B) (ha : ∑ u, ‖a u‖ ≤ A)
    (ht : ∀ p, ‖(if s p % (2 * B) < B then (1 : ℂ) else 0) - ∑ u, a u * F u p‖ ≤ ε / 4)
    (hF : ∀ u, ‖mix w' (F u) - mix w (F u)‖ ≤ ε / (4 * A)) :
    ‖mix w' (fun p => if 0 ≤ s p then 1 else 0) -
      mix w (fun p => if 0 ≤ s p then 1 else 0)‖ ≤ 3 * ε / 4 := by
  simp_rw [fun p => halfPeriod_iff _ _ (hs p)] at ht
  refine (expansion_transfer hw hw1 hw' hw'1 (by positivity) ha ht hF).trans ?_
  rw [show A * (ε / (4 * A)) = ε / 4 by field_simp]
  linarith

open MeasureTheory

/-- Adding one bounded jump costs its tail discrepancy. -/
private lemma add_jump {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Set ℝ} {f : ℝ → ℝ} {a e η : ℝ} (hs : MeasurableSet s) (ha : |a| ≤ 1)
    (ht : |μ.real s - ν.real s| ≤ η) (hf : Integrable f μ) (hg : Integrable f ν)
    (hd : |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤ e) :
    Integrable (f + s.indicator (fun _ => a)) μ ∧ Integrable (f + s.indicator (fun _ => a)) ν ∧
    |(∫ x, (f + s.indicator (fun _ => a)) x ∂μ) -
      ∫ x, (f + s.indicator (fun _ => a)) x ∂ν| ≤ e + η := by
  have hi : Integrable (s.indicator (fun _ => a)) μ := (integrable_const a).indicator hs
  have hj : Integrable (s.indicator (fun _ => a)) ν := (integrable_const a).indicator hs
  refine ⟨hf.add hi, hg.add hj, ?_⟩
  simp only [Pi.add_apply, integral_add hf hi, integral_add hg hj, integral_indicator_const a hs,
    smul_eq_mul]
  rw [add_sub_add_comm, ← sub_mul]
  refine (abs_add_le _ _).trans (add_le_add hd ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) ha).trans ht

/-- Any two probability laws with matching strict and weak tails to `η`
agree to `2 |S| η` on a unit-range function constant between the cuts in `S`.
The value at a cut need not match either neighboring interval. -/
theorem boundary_control {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {η : ℝ} (hw : ∀ r, |μ.real (Set.Ici r) - ν.real (Set.Ici r)| ≤ η)
    (hs : ∀ r, |μ.real (Set.Ioi r) - ν.real (Set.Ioi r)| ≤ η)
    (S : Finset ℝ) (f : ℝ → ℝ) (hr : ∀ x y, |f x - f y| ≤ 1)
    (hc : ∀ x y, (∀ r ∈ S, (r ≤ x ↔ r ≤ y) ∧ (r < x ↔ r < y)) → f x = f y) :
    Integrable f μ ∧ Integrable f ν ∧
      |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤ 2 * S.card * η := by
  induction S using Finset.induction_on_max generalizing f with
  | empty =>
    have eq : f = fun _ => f 0 := funext fun x => hc x 0 (by simp)
    rw [eq]
    exact ⟨integrable_const _, integrable_const _, by simp⟩
  | insert a S hS ih =>
    obtain ⟨t, hta, ht⟩ : ∃ t : ℝ, t < a ∧ ∀ r ∈ S, r < t := by
      by_cases h : S.Nonempty
      · obtain ⟨t, h₁, h₂⟩ := exists_between (hS _ (S.max'_mem h))
        exact ⟨t, h₂, fun r hr => lt_of_le_of_lt (S.le_max' _ hr) h₁⟩
      · exact ⟨a - 1, by linarith, by simp [not_nonempty_iff_eq_empty.mp h]⟩
    let cut := fun x : ℝ => if x < a then x else t
    have cut_lt (x : ℝ) : cut x < a := by unfold cut; split <;> assumption
    have cut_prev (x r : ℝ) (h : r ∈ S) : (r ≤ cut x ↔ r ≤ x) ∧ (r < cut x ↔ r < x) := by
      unfold cut
      split
      · simp
      · have h₁ := ht r h; have h₂ := hS r h
        constructor <;> constructor <;> intro <;> linarith
    have hconst (x y : ℝ) (h : ∀ r ∈ S, (r ≤ x ↔ r ≤ y) ∧ (r < x ↔ r < y)) :
        f (cut x) = f (cut y) := by
      apply hc
      intro r hr
      rcases mem_insert.mp hr with rfl | hm
      · simp [(cut_lt x).not_ge, (cut_lt y).not_ge, (cut_lt x).not_gt, (cut_lt y).not_gt]
      · exact ⟨(cut_prev x r hm).1.trans ((h r hm).1.trans (cut_prev y r hm).1.symm),
          (cut_prev x r hm).2.trans ((h r hm).2.trans (cut_prev y r hm).2.symm)⟩
    obtain ⟨hμ, hν, hgap⟩ := ih (fun x => f (cut x)) (fun x y => hr _ _) hconst
    obtain ⟨hμ', hν', hgap'⟩ := add_jump measurableSet_Ici (hr a t) (hw a) hμ hν hgap
    obtain ⟨hμ'', hν'', hgap''⟩ := add_jump measurableSet_Ioi (hr (a + 1) a) (hs a) hμ' hν' hgap'
    have heq : f = (fun x => f (cut x)) + (Set.Ici a).indicator (fun _ => f a - f t) +
        (Set.Ioi a).indicator (fun _ => f (a + 1) - f a) := by
      ext x
      rcases lt_trichotomy x a with h | rfl | h
      · simp [cut, h, Set.indicator, h.not_ge, h.not_gt]
      · simp [cut, Set.indicator]
      · have eq : f x = f (a + 1) := by
          apply hc
          intro r hm
          have hle : r ≤ a := by
            rcases mem_insert.mp hm with rfl | hr
            · exact le_rfl
            · exact (hS _ hr).le
          constructor <;> constructor <;> intro <;> linarith
        simp [cut, h.not_gt, h.le, h, Set.indicator]
        linarith
    have hn : a ∉ S := fun h => (hS _ h).false
    rw [heq, card_insert_of_notMem hn, Nat.cast_add, Nat.cast_one]
    exact ⟨hμ'', hν'', by linarith only [hgap'']⟩

private lemma same_sign (p : Polynomial ℝ) (x y : ℝ)
    (h : ∀ r ∈ p.roots, (r ≤ x ↔ r ≤ y) ∧ (r < x ↔ r < y)) :
    0 ≤ p.eval x ↔ 0 ≤ p.eval y := by
  by_cases hp : p = 0
  · simp [hp]
  have eq (r : ℝ) (hr : p.eval r = 0)
      (hrxy : (x ≤ r ∧ r ≤ y) ∨ (y ≤ r ∧ r ≤ x)) : x = y := by
    obtain ⟨hw, hs⟩ := h r ((Polynomial.mem_roots hp).mpr hr)
    rcases hrxy with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact le_antisymm (h₁.trans h₂) ((not_lt.mp (mt hs.mpr h₁.not_gt)).trans (hw.mpr h₂))
    · exact le_antisymm ((not_lt.mp (mt hs.mp h₁.not_gt)).trans (hw.mp h₂)) (h₁.trans h₂)
  constructor
  · intro hx
    by_contra! hy
    rcases le_total x y with hxy | hyx
    · obtain ⟨r, hr, hz⟩ := intermediate_value_Icc' hxy p.continuous.continuousOn
        (show (0 : ℝ) ∈ Set.Icc (p.eval y) (p.eval x) from ⟨hy.le, hx⟩)
      exact hy.not_ge ((eq r hz (.inl hr)) ▸ hx)
    · obtain ⟨r, hr, hz⟩ := intermediate_value_Icc hyx p.continuous.continuousOn
        (show (0 : ℝ) ∈ Set.Icc (p.eval y) (p.eval x) from ⟨hy.le, hx⟩)
      exact hy.not_ge ((eq r hz (.inr hr)) ▸ hx)
  · intro hy
    by_contra! hx
    rcases le_total x y with hxy | hyx
    · obtain ⟨r, hr, hz⟩ := intermediate_value_Icc hxy p.continuous.continuousOn
        (show (0 : ℝ) ∈ Set.Icc (p.eval x) (p.eval y) from ⟨hx.le, hy⟩)
      exact hx.not_ge ((eq r hz (.inl hr)).symm ▸ hy)
    · obtain ⟨r, hr, hz⟩ := intermediate_value_Icc' hyx p.continuous.continuousOn
        (show (0 : ℝ) ∈ Set.Icc (p.eval x) (p.eval y) from ⟨hx.le, hy⟩)
      exact hx.not_ge ((eq r hz (.inr hr)).symm ▸ hy)

/-- One-coordinate replacement for arbitrary combinations of polynomial
thresholds. In particular one law may be Gaussian and the other atomic.
Identically zero slices are allowed: their root multiset is empty. -/
theorem polynomial_boundary {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {η : ℝ} (hη : 0 ≤ η) (hw : ∀ r, |μ.real (Set.Ici r) - ν.real (Set.Ici r)| ≤ η)
    (hs : ∀ r, |μ.real (Set.Ioi r) - ν.real (Set.Ioi r)| ≤ η)
    (p : U → Polynomial ℝ) {d : ℕ} (hd : ∀ i, (p i).natDegree ≤ d)
    (A : (U → Prop) → ℝ) (hA : ∀ b c, |A b - A c| ≤ 1) :
    |(∫ x, A (fun i => 0 ≤ (p i).eval x) ∂μ) -
      ∫ x, A (fun i => 0 ≤ (p i).eval x) ∂ν| ≤ 2 * Fintype.card U * d * η := by
  let S := univ.biUnion fun i => (p i).roots.toFinset
  have hS : S.card ≤ Fintype.card U * d := by
    calc
      _ ≤ ∑ i, (p i).roots.toFinset.card := card_biUnion_le
      _ ≤ ∑ _i : U, d := sum_le_sum fun i _ =>
        (Multiset.toFinset_card_le _).trans ((p i).card_roots'.trans (hd i))
      _ = _ := by simp
  let f := fun x => A (fun i => 0 ≤ (p i).eval x)
  have hc (x y : ℝ) (h : ∀ r ∈ S, (r ≤ x ↔ r ≤ y) ∧ (r < x ↔ r < y)) : f x = f y := by
    apply congrArg A
    ext i
    exact same_sign _ x y fun r hr => h r
      (mem_biUnion.mpr ⟨i, mem_univ i, Multiset.mem_toFinset.mpr hr⟩)
  refine (boundary_control hw hs S f (fun _ _ => hA _ _) hc).2.2.trans ?_
  rw [mul_assoc 2 (Fintype.card U : ℝ) (d : ℝ)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hS)
    (by norm_num)) hη

end
end ThresholdCounting
