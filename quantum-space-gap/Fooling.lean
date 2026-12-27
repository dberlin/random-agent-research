module
public import AcceptCap
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! The single-cut lower bound of Theorem 2 for machines: a fooling family at
one cut, bounded error, Monte Carlo space `S` and bounded expected time on
the diagonal bound the size of the family. -/

@[expose] public section
namespace QuantumSpaceGap
open Matrix CappedInstrument Finset ComplexOrder Module
noncomputable section

namespace CappedInstrument

theorem finrank_boundary (d q : ℕ) : finrank ℝ (Boundary d q) = 2 * d * q ^ 2 + 2 := by
  change finrank ℝ ((Fin d → Matrix (Fin q) (Fin q) ℂ) × ℝ × ℝ) = _
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_pi_fintype]
  simp only [Module.finrank_matrix, Fintype.card_fin, Complex.finrank_real_complex,
    Module.finrank_self, sum_const, card_univ, smul_eq_mul]
  ring

end CappedInstrument

namespace WorkMachine
variable {α : Type} [Fintype α] (M : WorkMachine α) (w : List α)

def Control.running {n : ℕ} : Control n → Bool
  | .active _ => true
  | .accept => false
  | .reject => false

/-- Probability that the machine has not halted after `t` steps. -/
def aliveMass (t : ℕ) : ℝ :=
  ∑ h : Fin t → M.Choice, if (M.run w t h).control.running then (M.run w t h).mass else 0

theorem aliveMass_nonneg (t : ℕ) : 0 ≤ M.aliveMass w t :=
  sum_nonneg fun h _ => by split <;> [exact Frame.mass_nonneg _; exact le_rfl]

theorem acceptAt_nonneg (t : ℕ) : 0 ≤ M.acceptAt w t :=
  sum_nonneg fun h _ => by split <;> [exact Frame.mass_nonneg _; exact le_rfl]

theorem acceptMass_nonneg (S t : ℕ) : 0 ≤ M.acceptMass w S t :=
  sum_nonneg fun h _ => by split <;> [exact Frame.mass_nonneg _; exact le_rfl]

/-- The histories of length `t+1` carry exactly the mass that was still
running after `t` steps. -/
theorem total_succ (t : ℕ) :
    ∑ h : Fin (t+1) → M.Choice, (M.run w (t+1) h).mass = M.aliveMass w t := by
  rw [← (Fin.consEquiv (fun _ : Fin (t+1) => M.Choice)).sum_comp, Fintype.sum_prod_type, sum_comm,
    aliveMass]
  refine sum_congr rfl fun h _ => ?_
  have hs := M.run_supported w t h
  have cons := (M.run w t h).conservation
  have e : (∑ e : M.Choice, (M.run w (t+1) (Fin.consEquiv (fun _ : Fin (t+1) => M.Choice) (e, h))).mass) =
      ∑ e : M.Choice, (M.run w t h).weight e :=
    sum_congr rfl fun e _ => by
      rw [← (M.run w t h).tick_mass hs e]
      simp [run, Fin.consEquiv]
  rw [e]
  cases hc : (M.run w t h).control with
  | active c =>
    simp only [Frame.haltMass, hc, add_zero] at cons
    simpa [Control.running] using cons
  | accept =>
    simp only [Frame.haltMass, hc] at cons
    simpa [Control.running] using cons
  | reject =>
    simp only [Frame.haltMass, hc] at cons
    simpa [Control.running] using cons

theorem alive_step (t : ℕ) :
    M.aliveMass w (t+1) + M.acceptAt w (t+1) ≤ M.aliveMass w t := by
  rw [← M.total_succ w t, aliveMass, acceptAt, ← sum_add_distrib]
  refine sum_le_sum fun h _ => ?_
  have nn := (M.run w (t+1) h).mass_nonneg
  cases (M.run w (t+1) h).control <;> simp [Control.running, Control.accepting, nn]

theorem aliveMass_succ_le (t : ℕ) : M.aliveMass w (t+1) ≤ M.aliveMass w t := by
  have := M.alive_step w t
  have := M.acceptAt_nonneg w (t+1)
  linarith

theorem aliveMass_antitone : Antitone (M.aliveMass w) :=
  antitone_nat_of_succ_le (M.aliveMass_succ_le w)

/-- Acceptance after step `K` is bounded by the mass still running then. -/
theorem late_accept (K n : ℕ) :
    ∑ t ∈ range n, M.acceptAt w (K + 1 + t) ≤ M.aliveMass w K - M.aliveMass w (K + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have := M.alive_step w (K + n)
    rw [show K + 1 + n = K + n + 1 by omega, show K + (n + 1) = K + n + 1 by omega]
    linarith

theorem acceptWithin_le_add (S K T' : ℕ) :
    M.acceptWithin w S T' ≤ M.acceptWithin w S K + M.aliveMass w K := by
  rcases le_total T' K with le | le
  · refine le_add_of_le_of_nonneg ?_ (M.aliveMass_nonneg w K)
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      fun t _ _ => M.acceptMass_nonneg w S t
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le le
    rw [acceptWithin, show K + n + 1 = (K + 1) + n by omega, sum_range_add, ← acceptWithin]
    have late := M.late_accept w K n
    have := M.aliveMass_nonneg w (K + n)
    have : ∑ t ∈ range n, M.acceptMass w S (K + 1 + t) ≤ ∑ t ∈ range n, M.acceptAt w (K + 1 + t) :=
      sum_le_sum fun t _ => M.acceptMass_le w S _
    linarith

/-- Markov's inequality for the running time in tail-sum form. -/
theorem markov_time {T : ℝ} (time : ∀ N, ∑ t ∈ range N, M.aliveMass w t ≤ T) (K : ℕ) :
    K * M.aliveMass w K ≤ T := by
  refine le_trans ?_ (time K)
  have : ∑ _t ∈ range K, M.aliveMass w K ≤ ∑ t ∈ range K, M.aliveMass w t :=
    sum_le_sum fun t ht => M.aliveMass_antitone w (mem_range.mp ht).le
  simpa using this

/-- **Single-cut lower bound of Theorem 2.** Let `p i ++ z j` be a fooling
family at one cut: the machine accepts no crossed word with probability more
than `ε < 1/2`, and it accepts every diagonal word with probability at least
`1 - ε` on runs that use at most `S` work cells. If the expected running time
on the diagonal words is at most `T` (as the sum over `t` of the probability
of still running after `t` steps), then for every `K ≥ 4 T / (1 - 2 ε)` the
family has at most `(1 + 4 K / (1 - 2 ε)) ^ ((2 d q² + 2)²)` members, where
`d` and `q` are the numbers of classical configurations and the quantum
dimension at cap `S`. -/
theorem fooling_bound {ι : Type*} [Fintype ι] (S : ℕ) (hS : 1 ≤ S) (p z : ι → List α)
    {ε T : ℝ} (hε : ε < 1 / 2) {K : ℕ} (hK : 0 < K) (hTK : 4 * T ≤ (1 - 2 * ε) * K)
    (time : ∀ i N, ∑ t ∈ range N, M.aliveMass (p i ++ z i) t ≤ T)
    (diag : ∀ i, ∀ δ > 0, ∃ T', 1 - ε - δ ≤ M.acceptWithin (p i ++ z i) S T')
    (cross : ∀ i j, i ≠ j → ∀ T', M.acceptBy (p i ++ z j) T' ≤ ε) :
    (Fintype.card ι : ℝ) ≤
      (1 + 4 * K / (1 - 2 * ε)) ^ ((2 * M.d S * M.q S ^ 2 + 2) ^ 2) := by
  have hg : 0 < 1 - 2 * ε := by linarith
  have key := M.cut_bound S hS p z hK (ε := ε) (η := (1 - 2 * ε) / 2) (by positivity) ?_ cross
  · rw [finrank_boundary] at key
    convert key using 2
    field_simp
    ring
  · intro i
    obtain ⟨T', hT'⟩ := diag i ((1 - 2 * ε) / 4) (by positivity)
    have split := M.acceptWithin_le_add (p i ++ z i) S K T'
    have mk := M.markov_time (p i ++ z i) (time i) K
    have hKr : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have alive : M.aliveMass (p i ++ z i) K ≤ (1 - 2 * ε) / 4 := by
      refine le_of_mul_le_mul_left ?_ hKr
      linarith
    linarith

/-- The squared boundary dimension at cap `S` is singly exponential in `S`,
with the rate of the machine. -/
theorem boundary_dimension_bound (S : ℕ) (hS : 1 ≤ S) :
    (2 * M.d S * M.q S ^ 2 + 2) ^ 2 ≤ 2 ^ (2 * (M.rate * (S + 1) + 2)) := by
  have h := M.dimension_bound S hS
  have one : 1 ≤ 2 ^ (M.rate * (S + 1)) := Nat.one_le_two_pow
  have step : 2 * M.d S * M.q S ^ 2 + 2 ≤ 2 ^ (M.rate * (S + 1) + 2) := by
    rw [pow_add]
    nlinarith
  calc (2 * M.d S * M.q S ^ 2 + 2) ^ 2 ≤ (2 ^ (M.rate * (S + 1) + 2)) ^ 2 :=
        Nat.pow_le_pow_left step 2
    _ = 2 ^ (2 * (M.rate * (S + 1) + 2)) := by rw [← pow_mul, mul_comm]

/-- **Quantitative lower bound of Theorem 2.** There is a constant `c`
`M.rate` depending on the machine only such that a fooling family of `2 ^ h` members
at one cut, recognized with error `ε < 1/2` in Monte Carlo space `S` and
expected time at most `T` on the diagonal, satisfies
`h ≤ 2 ^ (2 (rate (S + 1) + 2)) · log₂ (1 + 4 K / (1 - 2 ε))` for every
`K ≥ 4 T / (1 - 2 ε)`: the space is at least of order `log h - log log K`. -/
theorem fooling_space_bound {ι : Type*} [Fintype ι] (S : ℕ) (hS : 1 ≤ S)
    (p z : ι → List α) {ε T : ℝ} (hε : ε < 1 / 2) {K : ℕ} (hK : 0 < K)
    (hTK : 4 * T ≤ (1 - 2 * ε) * K) (h : ℕ) (card : Fintype.card ι = 2 ^ h)
    (time : ∀ i N, ∑ t ∈ range N, M.aliveMass (p i ++ z i) t ≤ T)
    (diag : ∀ i, ∀ δ > 0, ∃ T', 1 - ε - δ ≤ M.acceptWithin (p i ++ z i) S T')
    (cross : ∀ i j, i ≠ j → ∀ T', M.acceptBy (p i ++ z j) T' ≤ ε) :
    (h : ℝ) ≤ 2 ^ (2 * (M.rate * (S + 1) + 2)) * Real.logb 2 (1 + 4 * K / (1 - 2 * ε)) := by
  have hg : 0 < 1 - 2 * ε := by linarith
  have bound := M.fooling_bound S hS p z hε hK hTK time diag cross
  rw [card] at bound
  have base : (1 : ℝ) ≤ 1 + 4 * K / (1 - 2 * ε) := by
    have : (0 : ℝ) ≤ 4 * K / (1 - 2 * ε) := by positivity
    linarith
  have log_nonneg : 0 ≤ Real.logb 2 (1 + 4 * K / (1 - 2 * ε)) :=
    Real.logb_nonneg (by norm_num) base
  have mono := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) bound
  push_cast at mono
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Real.logb_pow] at mono
  refine mono.trans (mul_le_mul_of_nonneg_right ?_ log_nonneg)
  exact_mod_cast M.boundary_dimension_bound S hS

end WorkMachine
end
end QuantumSpaceGap
