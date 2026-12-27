module
public import SudanGrid
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

noncomputable section
open Finset Real
open scoped Classical
namespace Sudan

variable {V : Type} [Fintype V] [DecidableEq V] {p : ℝ} {Y : Law (Finset V)}

/-- Binomial exponential moment from joint inclusion probabilities alone. -/
theorem ProductLaw.moment (h : ProductLaw p Y) :
    Y.E (fun y => 2^y.card) = (1+p)^Fintype.card V := by
  have eq (y : Finset V) : (2:ℝ)^y.card = ∑ A ∈ (univ : Finset V).powerset, hit (A ⊆ y) := by
    have he : ((univ : Finset V).powerset.filter fun A => A ⊆ y) = y.powerset := by
      ext A; simp
    have e (A : Finset V) : hit (A ⊆ y) = if A ⊆ y then 1 else 0 := by
      by_cases s : A ⊆ y <;> simp [s]
    simp_rw [e]
    rw [← sum_filter,he]; simp
  simp_rw [eq]
  rw [Y.sum _ (fun A y => hit (A ⊆ y))]
  change (∑ A ∈ (univ : Finset V).powerset, Y.pr (fun y => A ⊆ y)) = _
  simp_rw [h _]
  simpa using (prod_one_add (f := fun _ : V => p) univ).symm

/-- Multiplicative Chernoff at twice the mean, with the manuscript's 1/3. -/
theorem ProductLaw.chernoff (h : ProductLaw p Y) (hp : 0 ≤ p) (M : ℕ)
    (strict : 2 * (p * Fintype.card V) < M + 1) :
    Y.pr (fun y => M < y.card) ≤ exp (-(p * Fintype.card V) / 3) := by
  let μ := p * Fintype.card V
  have hm : 0 ≤ μ := by unfold μ; positivity
  have hh : exp (4*μ/3) * Y.pr (fun y => M < y.card) ≤ Y.E (fun y => 2^y.card) := by
    unfold Law.pr
    rw [← Y.scale]
    apply Y.mono
    intro y
    by_cases hy : M < y.card
    · rw [hit_true hy,mul_one]
      have hy' : (M:ℝ)+1 ≤ y.card := by exact_mod_cast hy
      have hμ : 2 * μ ≤ y.card := strict.le.trans hy'
      rw [← log_le_log_iff (exp_pos _) (by positivity),log_exp,log_pow]
      nlinarith [log_two_gt_d9, Nat.cast_nonneg (α := ℝ) y.card]
    · rw [hit_false hy,mul_zero]; positivity
  rw [h.moment] at hh
  have hbound : (1+p)^Fintype.card V ≤ exp μ := by
    unfold μ
    rw [mul_comm,exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp p]) _
  apply le_of_mul_le_mul_left _ (exp_pos (4*μ/3))
  rw [← exp_add]
  exact (hh.trans hbound).trans_eq (congrArg exp (by unfold μ; ring))

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem no_tail {d : ℕ} (hd : 1 ≤ d) {D : Law (Finset (Grid K))}
    (prod : ProductLaw (1/(6*d)) D) :
    D.pr (Accept d) ≤ exp (-((Fintype.card K : ℝ)^2) / (18*d)) +
      (Fintype.card K : ℝ)^(d+1) * (1/(6*d))^Fintype.card K := by
  let Q := Fintype.card K
  have dm : 0 < (d:ℝ) := by positivity
  have bound : Q^2 < (cutoff Q d+1)*(3*d) := by
    rw [cutoff,← Nat.div_lt_iff_lt_mul (by omega : 0 < 3*d)]
    exact Nat.lt_succ_self _
  have hr : (Q:ℝ)^2 < ((cutoff Q d:ℝ)+1)*(3*d) := by exact_mod_cast bound
  have cc : (Fintype.card (Grid K):ℝ) = (Q:ℝ)^2 := by simp [Grid,Q,sq]
  have m : 2*(1/(6*(d:ℝ))*Fintype.card (Grid K)) < (cutoff Q d:ℝ)+1 := by
    rw [cc]
    field_simp
    linarith
  have h := prod.chernoff (by positivity) (cutoff Q d) m
  rw [cc,show -(1/(6*(d:ℝ))*(Q:ℝ)^2)/3 = -((Q:ℝ)^2)/(18*d) by ring] at h
  exact (D.pr_or (fun _ hx => hx)).trans (add_le_add h (code_tail prod d))

/-- Explicit exponential rate, uniform in the width parameter. -/
theorem rare {ℓ Q : ℕ} (eq : Fintype.card K = Q) (hl : 1 ≤ ℓ)
    (large : 32 * ℓ ≤ Q) (cap : (Q:ℝ) ≤ (12*ℓ)^4)
    (room : 384*(ℓ:ℝ)^2*log Q ≤ Q) {D : Law (Finset (Grid K))}
    (prod : ProductLaw (1/(12*ℓ)) D) :
    D.pr (Accept (2*ℓ)) ≤ 2 * exp (-((Q:ℝ)*log Q)/8) := by
  have hq : 0 < (Q:ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hp : 0 < (ℓ:ℝ) := by positivity
  have l : (1:ℝ) ≤ ℓ := by exact_mod_cast hl
  have nq : 0 ≤ log Q := log_nonneg (by exact_mod_cast (show 1 ≤ Q by omega))
  have hlog := log_le_log hq cap
  rw [log_pow] at hlog
  norm_num at hlog
  have hp' : ProductLaw (1/(6*((2*ℓ : ℕ):ℝ))) D := by
    rw [show 6*((2*ℓ : ℕ):ℝ) = 12*ℓ by push_cast; ring]; exact prod
  refine (no_tail (by omega : 1 ≤ 2*ℓ) hp').trans ?_
  rw [eq,two_mul (exp _)]
  apply add_le_add
  · rw [exp_le_exp]
    push_cast
    have a : 36 * (ℓ:ℝ)*log Q ≤ Q := (mul_le_mul_of_nonneg_right
      (by nlinarith : 36 * (ℓ:ℝ) ≤ 384*ℓ^2) nq).trans room
    field_simp
    nlinarith
  · rw [← log_le_log_iff (by positivity) (exp_pos _),log_exp, log_mul (by positivity) (by positivity),
      log_pow, log_pow, log_div one_ne_zero (by positivity),log_one]
    have ll : 2*(ℓ:ℝ)+1 ≤ Q/8 := by
      rw [le_div_iff₀ (by norm_num : (0:ℝ)<8)]
      exact_mod_cast (show (2*ℓ+1)*8 ≤ Q by omega)
    push_cast
    rw [show 6 * (2 * (ℓ:ℝ)) = 12 * ℓ by ring]
    nlinarith [mul_le_mul_of_nonneg_right ll nq, mul_le_mul_of_nonneg_left hlog hq.le]

end Sudan
