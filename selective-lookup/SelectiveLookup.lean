module

public import EvenPairing
public import FiberWeight
public import PathMaximum
public import RowRate

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped Classical BigOperators

variable {I A P : Type*} [Fintype I] [Fintype A] [Fintype P]

/-- The table selects a fiber and a partition; all predictions and leaf domains
are fixed. For an additive sketch total w take tag x = w − U_X x and pick = U_Y. -/
theorem fiberPartitionCorrelation_le {V : Type*} [Fintype V]
    (tag : (I → A) → V) (pick : (A → Bool) → V)
    (p : I → A → ℝ) (hp : ∀ i a, 0 ≤ p i a)
    (domain : P → Set (I → A)) (predict : P → (I → A) → Bool)
    (selected : (A → Bool) → Finset P) (owner : (A → Bool) → (I → A) → P)
    (hmem : ∀ g x, owner g x ∈ selected g)
    (hpart : ∀ g j, j ∈ selected g → ∀ x, x ∈ domain j ↔ owner g x = j)
    {K : ℕ} (hK : ∀ g, (selected g).card ≤ K) {q : ℕ} (hq : 0 < q) (he : Even q) :
    (𝔼 g, |∑ x : I → A, (drawMass p x *
      (if tag x = pick g then tableSign (predict (owner g x) x) else 0)) *
      ∏ i, tableSign (g (x i))|) ≤
      (K : ℝ) * ((Fintype.card P : ℝ) * (𝔼 g, ∏ i, |rowForm (p i) g| ^ q)) ^
        (1 / (q : ℝ)) := by
  let t (j : P) (x : I → A) := if x ∈ domain j then tableSign (predict j x) else 0
  have ht (j : P) (x : I → A) : |t j x| ≤ 1 := by
    unfold t tableSign
    split_ifs <;> norm_num
  have h := tableMean_selectedFibers_le tag pick p hp univ t (fun j _ => ht j) selected
    (fun _ => subset_univ _) hK hq he
  rw [card_univ, tableMean_eq_expect, tableMean_eq_expect] at h
  refine le_trans (le_of_eq ?_) h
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
  simpa only [ite_true] using fiberPartitionCorrelation_le (fun _ => ()) (fun _ => ())
    p hp domain predict selected owner hmem hpart hK hq he

/-- The same tilted budget holds with a table-selected fiber and no image-size factor. -/
theorem fiberPartitionCorrelation_le_budget {V : Type*} [Fintype V]
    (tag : (I → A) → V) (pick : (A → Bool) → V)
    (p : I → A → ℝ) (hp : ∀ i a, 0 ≤ p i a)
    (domain : P → Set (I → A)) (predict : P → (I → A) → Bool)
    (selected : (A → Bool) → Finset P) (owner : (A → Bool) → (I → A) → P)
    (hmem : ∀ g x, owner g x ∈ selected g)
    (hpart : ∀ g j, j ∈ selected g → ∀ x, x ∈ domain j ↔ owner g x = j)
    {K : ℕ} (hK : ∀ g, (selected g).card ≤ K) {q : ℕ} (hq : 0 < q) (he : Even q)
    (m : I → ℝ) (hm : ∀ i, 0 < m i) (v : A → ℝ) {θ D : ℝ} (hqθ : (q : ℝ) ≤ θ)
    (hv : ∀ a, v a = θ * ∑ i, p i a / m i)
    (hD : (∑ a, Real.log (Real.cosh (v a))) ≤ θ * Fintype.card I - D) :
    (𝔼 g, |∑ x : I → A, (drawMass p x *
      (if tag x = pick g then tableSign (predict (owner g x) x) else 0)) *
      ∏ i, tableSign (g (x i))|) ≤
      (K : ℝ) * ((Fintype.card P : ℝ) *
        ((∏ i, m i ^ q) * (2 : ℝ) ^ Fintype.card I * Real.exp (-(q : ℝ) * D / θ))) ^
        (1 / (q : ℝ)) := by
  refine (fiberPartitionCorrelation_le tag pick p hp domain predict selected owner hmem hpart hK hq he).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ?_ ?_ (by positivity)) (by positivity)
  · rw [← tableMean_eq_expect]
    unfold tableMean
    positivity
  · exact mul_le_mul_of_nonneg_left (rowMoment_le_budget p hp m hm v hq hqθ hv hD) (by positivity)

/-- A finite certificate for a table-dependent partition in the upper estimate of Theorem 5. -/
theorem partitionCorrelation_le_budget (p : I → A → ℝ) (hp : ∀ i a, 0 ≤ p i a)
    (domain : P → Set (I → A)) (predict : P → (I → A) → Bool)
    (selected : (A → Bool) → Finset P) (owner : (A → Bool) → (I → A) → P)
    (hmem : ∀ g x, owner g x ∈ selected g)
    (hpart : ∀ g j, j ∈ selected g → ∀ x, x ∈ domain j ↔ owner g x = j)
    {K : ℕ} (hK : ∀ g, (selected g).card ≤ K) {q : ℕ} (hq : 0 < q) (he : Even q)
    (m : I → ℝ) (hm : ∀ i, 0 < m i) (v : A → ℝ) {θ D : ℝ} (hqθ : (q : ℝ) ≤ θ)
    (hv : ∀ a, v a = θ * ∑ i, p i a / m i)
    (hD : (∑ a, Real.log (Real.cosh (v a))) ≤ θ * Fintype.card I - D) :
    (𝔼 g, |∑ x : I → A, (drawMass p x * tableSign (predict (owner g x) x)) *
      ∏ i, tableSign (g (x i))|) ≤
      (K : ℝ) * ((Fintype.card P : ℝ) *
        ((∏ i, m i ^ q) * (2 : ℝ) ^ Fintype.card I * Real.exp (-(q : ℝ) * D / θ))) ^
        (1 / (q : ℝ)) := by
  simpa only [ite_true] using fiberPartitionCorrelation_le_budget (fun _ => ()) (fun _ => ())
    p hp domain predict selected owner hmem hpart hK hq he m hm v hqθ hv hD

end SelectiveLookup
