module

public import Mathlib

/-! Independent uniform restarts at selected state boundaries. -/

@[expose] public section

namespace AffineMemory

open Finset

variable {U Y T : Type*} [Fintype U] [Fintype T]

/-- A whole part of the partition is a kernel from an incoming state to
an output and a departing state. Restart it with an independent uniform input. -/
noncomputable def restartedPart (K : U → Y → T → ℝ) (y : Y) : ℝ :=
  (∑ u, ∑ t, K u y t) / Fintype.card U

theorem restartedPart_nonneg {K : U → Y → T → ℝ} (hn : ∀ u y t, 0 ≤ K u y t) (y : Y) :
    0 ≤ restartedPart K y :=
  div_nonneg (sum_nonneg fun u _ => sum_nonneg fun t _ => hn u y t) (Nat.cast_nonneg _)

theorem sum_restartedPart [Nonempty U] [Fintype Y] {K : U → Y → T → ℝ}
    (hs : ∀ u, ∑ y, ∑ t, K u y t = 1) : ∑ y, restartedPart K y = 1 := by
  unfold restartedPart
  rw [← Finset.sum_div, sum_comm]
  have hc : (Fintype.card U : ℝ) ≠ 0 := by positivity
  simp only [hs, sum_const, card_univ, nsmul_eq_mul, mul_one, div_self hc]

section Partition

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {A B Z : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, Fintype (B i)]
  (K : ∀ i, A i → Z i → B i → ℝ)

/-- The product of the actual restarted block laws is normalized. -/
theorem restart_probability [∀ i, Fintype (Z i)]
    (hs : ∀ i u, ∑ y, ∑ t, K i u y t = 1) :
    (∑ y : ∀ i, Z i, ∏ i, restartedPart (K i) (y i)) = 1 := by
  rw [← Fintype.prod_sum (fun i => restartedPart (K i))]
  exact prod_eq_one fun i _ => sum_restartedPart (hs i)

/-- For a chain, `incoming i t` is the preceding departing state (trivial at
the first part). The inequality even allows arbitrary deterministic wiring:
for each path and each part, the sum over all inputs includes the wired one. -/
theorem restart_domination (incoming : ∀ i, (∀ j, B j) → A i)
    (hn : ∀ i u y t, 0 ≤ K i u y t) (y : ∀ i, Z i) :
    (∑ t : ∀ i, B i, ∏ i, K i (incoming i t) (y i) (t i)) ≤
      (∏ i, (Fintype.card (A i) : ℝ)) * ∏ i, restartedPart (K i) (y i) := by
  let f := fun i (b : B i) => ∑ a, K i a (y i) b
  calc
    _ ≤ ∑ t : ∀ i, B i, ∏ i, f i (t i) := by
      refine sum_le_sum fun t _ => prod_le_prod₀ (fun i _ => hn i _ _ _) fun i _ => ?_
      exact single_le_sum (fun a _ => hn i a (y i) (t i)) (mem_univ (incoming i t))
    _ = _ := by
      rw [← Fintype.prod_sum f, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      have hc : (Fintype.card (A i) : ℝ) ≠ 0 := by positivity
      rw [restartedPart, mul_div_cancel₀ _ hc]
      exact sum_comm

/-- With padded alphabets this is precisely the additive price in bits. -/
theorem restart_bit_price (incoming : ∀ i, (∀ j, B j) → A i)
    (hn : ∀ i u y t, 0 ≤ K i u y t) (w : ι → ℕ)
    (hw : ∀ i, Fintype.card (A i) = 2 ^ w i) (y : ∀ i, Z i) :
    (∑ t : ∀ i, B i, ∏ i, K i (incoming i t) (y i) (t i)) ≤
      (2 : ℝ) ^ (∑ i, w i) * ∏ i, restartedPart (K i) (y i) := by
  have h := restart_domination K incoming hn y
  simpa only [hw, Nat.cast_pow, Nat.cast_ofNat, Finset.prod_pow_eq_pow_sum] using h

end Partition

end AffineMemory

end
