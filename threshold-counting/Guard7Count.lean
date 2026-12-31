module

public import Guard7List

@[expose] public section

/-!
# Counting the signed terms

The paper's parameter `A = ∑_{I independent} 2^{|I|}` is the number of signed
terms, which is `Fintype.card (Term L)`. Since every independent set has at
most `r` rows, `A ≤ ∑_{j ≤ r} 2^j binom(s, j)`, and in particular `A` is
polynomial in the input size at fixed rank.
-/

namespace ThresholdCounting.Guard7
open Finset ThresholdCounting.ProjectionGuard
open scoped Classical

variable {ι D : Type} [Fintype D] [Fintype ι] [DecidableEq ι] {L : ι → D → ℝ}

omit [Fintype ι] [DecidableEq ι] in
/-- Every independent set of rows has at most `finrank` elements. -/
theorem independentSet_card_le (I : IndependentSet L) :
    I.val.card ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range L)) := by
  let S := Submodule.span ℝ (Set.range L)
  have ind : LinearIndependent ℝ (fun i : I.val =>
      (⟨L i, Submodule.subset_span (Set.mem_range_self i.val)⟩ : S)) :=
    I.property.codRestrict S _
  simpa only [Fintype.card_coe] using ind.fintype_card_le_finrank

omit [Fintype D] in
/-- The paper's bound `A ≤ ∑_{j=0}^{r} 2^j binom(s, j)`. -/
theorem term_card_le {r : ℕ} (hr : ∀ I : IndependentSet L, I.val.card ≤ r) :
    Fintype.card (Term L) ≤ ∑ j ∈ range (r + 1), 2 ^ j * (Fintype.card ι).choose j := by
  classical
  rw [term_card L]
  have h1 : ∑ I : IndependentSet L, 2 ^ I.val.card =
      ∑ s ∈ univ.filter (fun s : Finset ι => LinearIndependent ℝ (fun i : s => L i)),
        2 ^ s.card :=
    (Finset.sum_subtype _ (fun s : Finset ι => by simp)
      (fun s : Finset ι => 2 ^ s.card)).symm
  have h2 : ∑ s ∈ univ.filter (fun s : Finset ι => LinearIndependent ℝ (fun i : s => L i)),
        2 ^ s.card ≤
      ∑ s ∈ univ.filter (fun s : Finset ι => s.card ≤ r), 2 ^ s.card := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun s hs => ?_) (fun _ _ _ => Nat.zero_le _)
    simp only [mem_filter, mem_univ, true_and] at hs ⊢
    exact hr ⟨s, hs⟩
  have h3 : ∑ s ∈ univ.filter (fun s : Finset ι => s.card ≤ r), 2 ^ s.card ≤
      ∑ j ∈ range (r + 1), 2 ^ j * (Fintype.card ι).choose j := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := range (r + 1))
      (fun s hs => by
        simp only [mem_filter, mem_univ, true_and] at hs
        simp only [mem_range]
        omega)]
    refine Finset.sum_le_sum fun j _ => ?_
    have hsub : ((univ.filter (fun s : Finset ι => s.card ≤ r)).filter
        (fun s => s.card = j)) ⊆ (univ : Finset ι).powersetCard j := by
      intro s hs
      simp only [mem_filter] at hs
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs.2⟩
    calc ∑ s ∈ (univ.filter (fun s : Finset ι => s.card ≤ r)).filter (fun s => s.card = j),
          2 ^ s.card
        = ∑ _s ∈ (univ.filter (fun s : Finset ι => s.card ≤ r)).filter (fun s => s.card = j),
            2 ^ j := by
          refine Finset.sum_congr rfl fun s hs => ?_
          simp only [mem_filter] at hs
          rw [hs.2]
      _ = ((univ.filter (fun s : Finset ι => s.card ≤ r)).filter
            (fun s => s.card = j)).card * 2 ^ j := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ((univ : Finset ι).powersetCard j).card * 2 ^ j :=
          Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
      _ = 2 ^ j * (Fintype.card ι).choose j := by
          rw [Finset.card_powersetCard, Finset.card_univ]; ring
  omega

omit [Fintype D] in
/-- At fixed rank the number of signed terms is polynomial in the number of
rows: `A ≤ (r+1) (2(s+1))^r`. -/
theorem term_card_le_pow {r : ℕ} (hr : ∀ I : IndependentSet L, I.val.card ≤ r) :
    Fintype.card (Term L) ≤ (r + 1) * (2 * (Fintype.card ι + 1)) ^ r := by
  refine (term_card_le hr).trans ?_
  have step : ∀ j ∈ range (r + 1), 2 ^ j * (Fintype.card ι).choose j ≤
      (2 * (Fintype.card ι + 1)) ^ r := by
    intro j hj
    rw [mem_range] at hj
    calc 2 ^ j * (Fintype.card ι).choose j ≤ 2 ^ j * (Fintype.card ι + 1) ^ j :=
          Nat.mul_le_mul_left _ ((Nat.choose_le_sub_pow _ j).trans
            (Nat.pow_le_pow_left (by omega) j))
      _ = (2 * (Fintype.card ι + 1)) ^ j := by rw [mul_pow]
      _ ≤ (2 * (Fintype.card ι + 1)) ^ r := Nat.pow_le_pow_right (by omega) (by omega)
  calc ∑ j ∈ range (r + 1), 2 ^ j * (Fintype.card ι).choose j
      ≤ ∑ _j ∈ range (r + 1), (2 * (Fintype.card ι + 1)) ^ r := Finset.sum_le_sum step
    _ = (r + 1) * (2 * (Fintype.card ι + 1)) ^ r := by rw [Finset.sum_const, card_range, smul_eq_mul]

end ThresholdCounting.Guard7
