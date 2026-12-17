import Erasure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Max

namespace RestrictionEnvelope
open Finset
variable {ι κ : Type} [DecidableEq ι] [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]

/-- The maximizer need not be the same at two successive scales. -/
theorem envelope (g : κ → Finset ι → ℝ) (h0 : ∀ k, g k ∅ = 0)
    (bound : ∀ k s, g k s ≤ s.card) (gain : ∀ k, IncreasingGains (g k))
    {u a δ : ℝ} {N : ℕ} (hu : 0 < u) (ha : 0 < a) (hd : 0 < δ)
    (start : ∃ k, a ≤ fraction (g k) u) (room : 2^N * u ≤ 1)
    (long : 1 < a * (1 + δ/2)^N) :
    ∃ i < N, ∃ k, let p := 2^i * u;
      (∀ b, fraction (g b) p ≤ fraction (g k) p) ∧
      a ≤ fraction (g k) p ∧ correlation (g k) p ≤ δ * fraction (g k) p := by
  have winner (p : ℝ) : ∃ k, ∀ b, fraction (g b) p ≤ fraction (g k) p := by
    obtain ⟨k,_,hk⟩ := exists_max_image univ (fun b => fraction (g b) p) univ_nonempty
    exact ⟨k,fun b => hk b (mem_univ b)⟩
  by_contra bad
  have rise : ∀ i ≤ N, ∃ k, a * (1 + δ/2)^i ≤ fraction (g k) (2^i * u) := by
    intro i
    induction i with
    | zero => intro _; simpa using start
    | succ i ih =>
      intro hi
      let p := 2^i * u
      have pos : 0 < p := mul_pos (pow_pos (by norm_num) _) hu
      have eq : 2^(i+1) * u = 2*p := by unfold p; ring
      have next : 2*p ≤ 1 := by
        rw [← eq]
        exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) hu.le).trans room
      obtain ⟨k,hk⟩ := winner p
      obtain ⟨b,hb⟩ := ih (Nat.le_of_succ_le hi)
      have base := hb.trans (hk b)
      have factor : 1 ≤ 1 + δ/2 := by linarith
      have floor : a ≤ fraction (g k) p :=
        (le_mul_of_one_le_right ha.le (one_le_pow₀ factor)).trans base
      have high : δ * fraction (g k) p < correlation (g k) p :=
        lt_of_not_ge fun h => bad ⟨i,hi,k,hk,floor,h⟩
      have charge := (correlation_bounds (h0 k) (gain k) pos next).2
      refine ⟨k, ?_⟩
      rw [eq, pow_succ, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right base (by linarith : 0 ≤ 1+δ/2)).trans (by linarith)
  obtain ⟨k,hk⟩ := rise N le_rfl
  exact long.not_ge (hk.trans (fraction_cap (bound k) (mul_pos (pow_pos (by norm_num) _) hu) room))

/-- A finite upper bound with a universal constant, independent of the number of labels. -/
noncomputable def scales (a δ : ℝ) : ℕ := ⌊4 * Real.log (1/a) / δ⌋₊ + 1

theorem scales_le {a δ : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hd : 0 < δ) :
    (scales a δ : ℝ) ≤ 4 * Real.log (1/a) / δ + 1 := by
  have hp := Real.log_nonneg ((le_div_iff₀ ha).mpr (by simpa using ha'))
  unfold scales
  rw [Nat.cast_add, Nat.cast_one]
  linarith only [Nat.floor_le (show 0 ≤ 4 * Real.log (1/a) / δ by positivity)]

theorem scales_suffice {a δ : ℝ} (ha : 0 < a) (hd : 0 < δ) (small : δ ≤ 1) :
    1 < a * (1+δ/2)^(scales a δ) := by
  have pos : 0 < 1 + δ/2 := by linarith
  have logstep : δ/4 ≤ Real.log (1+δ/2) := by
    apply le_trans _ (Real.lt_log_one_add_of_pos (show 0 < δ/2 by linarith)).le
    rw [le_div_iff₀ (by linarith : 0 < δ/2+2)]
    nlinarith
  have steps : 4 * Real.log (1/a) < (scales a δ : ℝ) * δ := by
    apply (div_lt_iff₀ hd).mp
    unfold scales
    rw [Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  rw [one_div, Real.log_inv] at steps
  have growth := mul_le_mul_of_nonneg_left logstep (Nat.cast_nonneg (α := ℝ) (scales a δ))
  apply (Real.log_lt_log_iff (by norm_num : (0:ℝ) < 1) (mul_pos ha (pow_pos pos _))).mp
  rw [Real.log_one, Real.log_mul ha.ne' (pow_pos pos _).ne', Real.log_pow]
  linarith

#print axioms envelope
#print axioms scales_le
#print axioms scales_suffice
end RestrictionEnvelope
