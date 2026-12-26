module
public import Gap

/-! The collapse can be proved without identifying the minimum safe cap,
or assuming compatibility between the instruments at different caps. -/

@[expose] public section
namespace QuantumSpaceGap
variable {α : Type}

/-- Finite audit at a *single* cap. A sufficiently long clean initial
segment of lengths rules out any positive first-exit probability. -/
theorem CappedInstrument.clean_segment {d q o k : ℕ} (M : CappedInstrument α d q o k)
    {n : ℕ} (fits : (2 * (d * q^2) + 1).choose (d * q^2) ≤ n)
    (clean : ∀ w : List α, w.length < n → ∀ t < (w.length+2) * (d * q^2), M.exitMass w t = 0) :
    ∀ w t, M.exitMass w t = 0 := by
  intro w t
  by_contra ne
  have pos := lt_of_le_of_ne (M.exitMass_nonneg w t) (Ne.symm ne)
  obtain ⟨y,hy,u,hu,h⟩ := M.short_exit [] ⟨w,t,pos⟩
  simp only [List.nil_append] at h hu
  exact h.ne' (clean y (hy.trans_le fits) u hu)

/-- A nondecreasing budget that is not Ω(log log n) admits a single
positive cap covering all words. The premise checks only the bounded time
horizon, and only when a cap dominates the budget on the given input. -/
theorem constant_cap {d q o k : ℕ → ℕ} (M : ∀ S, 1 ≤ S → CappedInstrument α (d S) (q S) (o S) (k S))
    {C : ℕ} (growth : ∀ S ≥ 1, d S * q S ^ 2 ≤ 2 ^ (C * (S + 1)))
    {s : ℕ → ℕ} (mono : Monotone s) (A B : ℕ)
    (budget : ∀ S (h : 1 ≤ S) (w : List α), A * s w.length + B ≤ S →
      ∀ t < (w.length+2) * (d S * q S ^ 2), (M S h).exitMass w t = 0)
    (small : ∀ L : ℕ, 0 < L → ∀ N : ℕ, ∃ n ≥ N, L * s n < Nat.log 2 (Nat.log 2 n)) :
    ∃ S, ∃ h : 1 ≤ S, ∀ w t, (M S h).exitMass w t = 0 := by
  let K := 2 * C + 2
  have hK : 0 < K := by unfold K; omega
  obtain ⟨n,hn,low⟩ := small (2 * K * (A+1)) (by positivity) (2 ^ (2 ^ (2*K*(B+1))))
  let S := A * s n + B + 1
  have hS : 1 ≤ S := by unfold S; omega
  have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  have high := Nat.le_log_of_pow_le (by decide : 1 < 2) hlog
  have enough : K * S ≤ Nat.log 2 (Nat.log 2 n) := by
    have eq : 2 * (K * S) = 2*K*A*s n + 2*K*(B+1) := by unfold S; ring
    have le := Nat.mul_le_mul_right (s n) (Nat.mul_le_mul_left (2*K) (Nat.le_succ A))
    exact Nat.le_of_mul_le_mul_left
      (eq.le.trans ((Nat.add_le_add (le.trans low.le) high).trans_eq (two_mul _).symm))
      (by decide : 0 < 2)
  have pos : 0 < n := (Nat.pow_pos (by decide : 0 < 2)).trans_le hn
  have pos' : 0 < Nat.log 2 n := (Nat.pow_pos (by decide : 0 < 2)).trans_le hlog
  have fits := (width_bound hS (growth S hS)).trans (Nat.pow_le_of_le_log pos.ne'
    (Nat.pow_le_of_le_log pos'.ne' enough))
  refine ⟨S,hS,(M S hS).clean_segment fits ?_⟩
  intro w hw
  apply budget
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left A (mono hw.le)) B).trans (Nat.le_succ _)

end QuantumSpaceGap
