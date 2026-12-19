import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-! The finite extraction steps in Lemma 4. The classifier records the
small mask and the bits outside the proposed large mask. -/
namespace LinearSemanticBounds
open Finset

/-- A classifier using at most `labels.card` names loses at most
`labels.card * threshold` points in its small classes. -/
theorem small_classes {X L : Type} [DecidableEq L] (H : Finset X)
    (labels : Finset L) (name : X → L) (covers : ∀ x ∈ H, name x ∈ labels)
    (threshold : ℕ) :
    (H.filter fun x => (H.filter fun y => name y = name x).card < threshold).card ≤
      labels.card * threshold := by
  let small := H.filter fun x => (H.filter fun y => name y = name x).card < threshold
  calc
    _ = ∑ x ∈ small, ∑ l ∈ labels, (if name x = l then 1 else (0 : ℕ)) := by
      have unit : ∀ x ∈ small, (∑ l ∈ labels, if name x = l then 1 else (0 : ℕ)) = 1 := by
        intro x hx
        simp [covers x (mem_filter.mp hx).1]
      rw [sum_congr rfl unit]
      simp [small]
    _ ≤ ∑ _l ∈ labels, threshold := by
      rw [sum_comm]
      refine sum_le_sum fun l _ => ?_
      let cell := small.filter fun x => name x = l
      have bound : cell.card ≤ threshold := by
        by_cases ne : cell.Nonempty
        · obtain ⟨x, hx⟩ := ne
          obtain ⟨hs, heq⟩ := mem_filter.mp hx
          have low := (mem_filter.mp hs).2
          rw [heq] at low
          apply le_trans _ low.le
          exact card_le_card fun y hy => mem_filter.mpr
            ⟨(mem_filter.mp (mem_filter.mp hy).1).1, (mem_filter.mp hy).2⟩
        · simp [not_nonempty_iff_eq_empty.mp ne]
      simpa [cell] using bound
    _ = _ := by simp

/-- Compare the total number of surviving rows with the loss on bad
masks and a proposed bound for every other mask. No independence of
survival events for different rows is used. -/
theorem select_mask {B : Type} [DecidableEq B] (masks bad : Finset B)
    (survivors : B → ℕ) (rows target : ℕ)
    (cap : ∀ b ∈ masks, survivors b ≤ rows)
    (mass : bad.card * rows + masks.card * target < ∑ b ∈ masks, survivors b) :
    ∃ b ∈ masks, b ∉ bad ∧ target < survivors b := by
  by_contra failure
  have point : ∀ b ∈ masks, survivors b ≤ (if b ∈ bad then rows else 0) + target := by
    intro b hb
    by_cases h : b ∈ bad
    · simpa [h] using (cap b hb).trans (Nat.le_add_right rows target)
    · have bound : survivors b ≤ target := le_of_not_gt fun larger => failure ⟨b,hb,h,larger⟩
      simpa [h] using bound
  apply mass.not_ge
  refine (sum_le_sum point).trans ?_
  rw [sum_add_distrib, ← sum_filter]
  have sub : masks.filter (fun b => b ∈ bad) ⊆ bad := fun _ hb => (mem_filter.mp hb).2
  have left := Nat.mul_le_mul_right rows (card_le_card sub)
  simpa using Nat.add_le_add_right left (masks.card * target)

/-- On a fixed cut sequence, `fits` is consistency for one segment;
`locality` says it only inspects the coordinates in its query set. -/
theorem mix {I J : Type} [DecidableEq I] {Path : I → Type}
    (query : ∀ i, Path i → Set J) (fits : ∀ i, Path i → (J → Bool) → Prop)
    (locality : ∀ i p u v, fits i p u → (∀ j ∈ query i p, u j = v j) → fits i p v)
    (red : Finset I) (A B : Set J) [DecidablePred (· ∈ A)]
    (left right : ∀ i, Path i) (anchor y z : J → Bool)
    (first : ∀ i ∈ red, fits i (left i) y) (second : ∀ i ∉ red, fits i (right i) z)
    (missB : ∀ i ∈ red, Disjoint (query i (left i)) B)
    (missA : ∀ i ∉ red, Disjoint (query i (right i)) A)
    (legA : ∀ j ∉ A, y j = anchor j) (legB : ∀ j ∉ B, z j = anchor j) :
    ∀ i, fits i (if i ∈ red then left i else right i) (fun j => if j ∈ A then y j else z j) := by
  intro i
  by_cases hi : i ∈ red
  · rw [ite_eq_left hi]
    apply locality i _ y _ (first i hi)
    intro j hj
    by_cases h : j ∈ A
    · exact (ite_eq_left h).symm
    · have hB := Set.disjoint_left.mp (missB i hi) hj
      simp [h, legA j h, legB j hB]
  · rw [ite_eq_right hi]
    apply locality i _ z _ (second i hi)
    intro j hj
    exact (ite_eq_right (Set.disjoint_left.mp (missA i hi) hj)).symm

#print axioms small_classes
#print axioms select_mask
#print axioms mix
end LinearSemanticBounds
