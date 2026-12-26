module

public import EvenPairing
public import PathMaximum

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped Classical BigOperators

variable {I A P : Type*} [Fintype I] [Fintype A] [Fintype P]

/-- The table chooses a partition, but the individual leaf domains and
predictions are fixed. The owner of a tuple is its unique selected leaf. -/
theorem partitionCorrelation_le (p : I → A → ℝ) (hp : ∀ i a, 0 ≤ p i a)
    (domain : P → Set (I → A)) (predict : P → (I → A) → Bool)
    (selected : (A → Bool) → Finset P) (owner : (A → Bool) → (I → A) → P)
    (hmem : ∀ g x, owner g x ∈ selected g)
    (hpart : ∀ g j, j ∈ selected g → ∀ x, x ∈ domain j ↔ owner g x = j)
    {K : ℕ} (hK : ∀ g, (selected g).card ≤ K) {q : ℕ} (hq : 0 < q) (he : Even q) :
    (𝔼 g, |∑ x : I → A, (drawMass p x * tableSign (predict (owner g x) x)) *
      ∏ i, tableSign (g (x i))|) ≤
      (K : ℝ) * ((Fintype.card P : ℝ) * (𝔼 g, ∏ i, |rowForm (p i) g| ^ q)) ^
        (1 / (q : ℝ)) := by
  let t (j : P) (x : I → A) := if x ∈ domain j then tableSign (predict j x) else 0
  have ht (j : P) (x : I → A) : |t j x| ≤ 1 := by
    unfold t tableSign
    split_ifs <;> norm_num
  refine le_trans (le_of_eq ?_) (expect_selectedPaths_le p hp t ht selected hK hq he)
  apply expect_congr rfl
  intro g _
  apply congrArg abs
  unfold pathValue
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_eq_single_of_mem (owner g x) (hmem g x)]
  · simp only [t, ite_eq_left ((hpart g _ (hmem g x) x).mpr rfl), drawMass]
  · intro j hj hne
    have hx : x ∉ domain j := fun hx => hne ((hpart g j hj x).mp hx).symm
    simp [t, hx]

end SelectiveLookup
