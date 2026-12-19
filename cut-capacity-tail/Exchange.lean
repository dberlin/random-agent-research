module
public import TailModel

@[expose] public section
noncomputable section
namespace CutTail
open Finset

variable {V : Type} [DecidableEq V] {F : Finset V → ℝ} {a r : V → ℝ}
  {S T : Finset V} {p q : Point}

-- Dropping S \ T from a winner costs more in prices than adding it to T costs in F.
private theorem drop_bound (hs : Submod F) (wp : Wins F a r S p) (h : (S \ T).Nonempty) :
    F (S ∪ T) - F T < ∑ k ∈ S \ T, price a r p k := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨hkS, hkT⟩ := mem_sdiff.mp hk
  have hne : S ∩ T ≠ S := fun e => hkT (mem_inter.mp (e.symm ▸ hkS : k ∈ S ∩ T)).2
  have hsum := sum_sdiff (f := price a r p) (show S ∩ T ⊆ S from inter_subset_left)
  have diff : S \ (S ∩ T) = S \ T := by
    ext x
    simp only [mem_sdiff, mem_inter]
    grind
  rw [diff] at hsum
  linarith only [wp _ hne, hs S T, hsum]

private theorem add_bound (wq : Wins F a r T q) (h : (S \ T).Nonempty) :
    ∑ k ∈ S \ T, price a r q k < F (S ∪ T) - F T := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨hkS, hkT⟩ := mem_sdiff.mp hk
  have hne : S ∪ T ≠ T := by
    intro e
    exact hkT (e ▸ (mem_union_left T hkS : k ∈ S ∪ T))
  have hsum := sum_sdiff (f := price a r q) (show T ⊆ S ∪ T from subset_union_right)
  have diff : (S ∪ T) \ T = S \ T := by
    ext x
    simp only [mem_sdiff, mem_union]
    grind
  rw [diff] at hsum
  linarith only [wq _ hne, hsum]

private theorem singleton_bounds (hs : Submod F) (wp : Wins F a r S p) (wq : Wins F a r T q)
    {i : V} (h : S \ T = {i}) :
    price a r q i < marginal F i T ∧ marginal F i T < price a r p i := by
  have hne : (S \ T).Nonempty := h.symm ▸ singleton_nonempty i
  have hu : S ∪ T = insert i T := by
    ext k
    have hk : k ∈ S \ T ↔ k ∈ ({i} : Finset V) := by rw [h]
    simp only [mem_sdiff, mem_singleton] at hk
    simp only [mem_union, mem_insert]
    grind
  simpa only [h, hu, sum_singleton, marginal] using
    And.intro (add_bound wq hne) (drop_bound hs wp hne)

-- The sign of the slope change determines which endpoint gives the lower bound.
omit [DecidableEq V] in
private theorem price_between (ha : ∀ i, 0 < a i) {i j k : V}
    (hi : price a r p i < price a r q i) (hj : price a r p j < price a r q j)
    (h : r i ≤ r k ∧ r k ≤ r j) : price a r p k < price a r q k := by
  unfold price at hi hj ⊢
  apply mul_lt_mul_of_pos_left _ (ha k)
  rcases le_total p.2 q.2 with hpq | hqp
  · linarith only [(mul_lt_mul_iff_right₀ (ha i)).mp hi,
      mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr hpq)]
  · linarith only [(mul_lt_mul_iff_right₀ (ha j)).mp hj,
      mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr hqp)]

theorem exchange {F : Finset V → ℝ} {a r : V → ℝ} (ha : ∀ i, 0 < a i) (hs : Submod F)
    (allW : ∀ S, ∃ p, Wins F a r S p) {S T : Finset V} {p q : Point}
    (wp : Wins F a r S p) (wq : Wins F a r T q) (br : Bracket r S T)
    (same : ∀ i ∈ S \ T, price a r p i ≤ marginal F i T ↔ price a r q i ≤ marginal F i T) :
    False := by
  obtain ⟨i, hi, j, hj, hrest, between⟩ := br
  let U := insert i (insert j (S ∩ T))
  obtain ⟨z, wz⟩ := allW U
  have di : U \ T = {i} := by
    ext k
    simp only [U, mem_sdiff, mem_insert, mem_inter, mem_singleton]
    grind
  have dj : U \ S = {j} := by
    ext k
    simp only [U, mem_sdiff, mem_insert, mem_inter, mem_singleton]
    grind
  obtain ⟨qi, zi⟩ := singleton_bounds hs wz wq di
  have pi := ((same i hi).mpr qi.le).trans_lt zi
  obtain ⟨pj₀, zj⟩ := singleton_bounds hs wz wp dj
  have pj := pj₀.trans zj
  have diff : S \ U = (S \ T).erase i := by
    ext k
    simp only [U, mem_sdiff, mem_insert, mem_inter, mem_erase]
    grind
  have hne : (S \ U).Nonempty := by rw [diff]; exact nonempty_iff_ne_empty.mpr hrest
  have hsum : ∑ k ∈ S \ U, price a r p k ≤ ∑ k ∈ S \ U, price a r z k := by
    apply sum_le_sum
    intro k hk
    rw [diff] at hk
    exact (price_between ha pi pj (between k (mem_erase.mp hk).2)).le
  exact hsum.not_gt ((add_bound wz hne).trans (drop_bound hs wp hne))

end CutTail
