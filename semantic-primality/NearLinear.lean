import LinearDeadline

namespace NearLinear
open GrowingBudget Filter Real

/-- Theorem 1 for any accepted subset of density at least `(m+1)⁻³`.
The fixed-linear theorem permits the explicit choice c=1. -/
theorem dense_subset : ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧
    ∀ᶠ m : ℕ in atTop, ∀ {N T : ℕ} (P : Program m N) (Y : Finset (Input m)),
      (T:ℝ) ≤ (1+c)*m → P.Sound T → 2^m ≤ (m+1)^3 * Y.card →
      (∀ y ∈ Y, P.Accept T y) → (2:ℝ)^(δ*m) ≤ N := by
  obtain ⟨δ,hδ,h⟩ := LinearDeadline.dense_size (1+1) (by norm_num) 3
  refine ⟨1,δ,by norm_num,hδ,?_⟩
  filter_upwards [h] with m he N T P Y ht hs hy ha
  have sub : Y ⊆ P.accepted T := fun _ hx => (Program.mem_accepted P).mpr (ha _ hx)
  exact he P ht hs (hy.trans (Nat.mul_le_mul_left _ (Finset.card_le_card sub)))

/-- Full bit length, counting queries to the leading bit. -/
theorem primes : ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧
    ∀ᶠ n : ℕ in atTop, ∀ {N T : ℕ} (P : Program n N),
      (T:ℝ) ≤ (1+c)*n → P.TestsPrimes T → (2:ℝ)^(δ*n) ≤ N := by
  obtain ⟨δ,hδ,h⟩ := LinearDeadline.prime_size (1+1) (by norm_num)
  exact ⟨1,δ,by norm_num,hδ,h⟩

/-- The stronger fixed-linear result charges no read-vector term. In
particular adding the logarithm of any nonempty collection of vectors is valid. -/
theorem vector_tradeoff (K : ℝ) (hk : 1 ≤ K) : ∃ η : ℝ, 0 < η ∧
    ∀ᶠ m : ℕ in atTop, ∀ {N T : ℕ} (P : Program m N) (R : Finset (Fin m → ℕ)),
      (T:ℝ) ≤ K*m → P.Sound T → (P.accepted T).Nonempty → R.Nonempty →
      η*m ≤ logb 2 N + logb 2 R.card + logb 2 ((2:ℝ)^m / (P.accepted T).card) := by
  obtain ⟨η,hη,h⟩ := LinearDeadline.tradeoff K hk
  refine ⟨η,hη,?_⟩
  filter_upwards [h] with m he N T P R ht hs hn hr
  have hl : 0 ≤ logb 2 R.card := div_nonneg
    (log_nonneg (by exact_mod_cast (show 1 ≤ R.card from Finset.card_pos.mpr hr))) (by positivity)
  linarith [he P ht hs hn]

#print axioms dense_subset
#print axioms primes
#print axioms vector_tradeoff
end NearLinear
