module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace RankPrefixes
open Finset

section Product
variable {A B : Type} [LinearOrder A] [LinearOrder B] [Fintype A] [Fintype B]

/-- Count raw pairs using the lexicographic comparison, including the key itself. -/
def lexRank (a : A) (b : B) : ℕ :=
  #{p : A × B | toLex p ≤ toLex (a, b)}

theorem rank_formula (a : A) (b : B) :
    lexRank a b = #{x | x < a} * Fintype.card B + #{y | y ≤ b} := by
  let left := (univ.filter (· < a)) ×ˢ (univ : Finset B)
  let same := ({a} : Finset A) ×ˢ (univ.filter (· ≤ b))
  have partition : univ.filter (fun p : A × B => toLex p ≤ toLex (a, b)) = left ∪ same := by
    ext p
    simp only [left, same, mem_filter, mem_univ, mem_union, mem_product, mem_singleton,
      Prod.Lex.toLex_le_toLex, true_and, and_true]
  have separate : Disjoint left same := by
    refine disjoint_left.mpr ?_
    intro p hl hs
    have hlt := (mem_filter.mp (mem_product.mp hl).1).2
    have heq := mem_singleton.mp (mem_product.mp hs).1
    exact (ne_of_lt hlt) heq
  unfold lexRank
  rw [partition, card_union_of_disjoint separate]
  simp [left, same]

/-- The first whole suffix block is exactly the set with least prefix. -/
theorem first_block (a : A) (b : B) :
    lexRank a b ≤ Fintype.card B ↔ ∀ x, a ≤ x := by
  rw [rank_formula]
  constructor
  · intro h x
    by_contra! hx
    have one : 1 ≤ #{z | z < a} := card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
    have pos : 0 < #{y | y ≤ b} := card_pos.mpr ⟨b, mem_filter.mpr ⟨mem_univ _, le_rfl⟩⟩
    have large := Nat.mul_le_mul_right (Fintype.card B) one
    rw [one_mul] at large
    omega
  · intro h
    have empty : univ.filter (· < a) = ∅ := by
      ext x
      simp [not_lt_of_ge (h x)]
    rw [empty, card_empty, zero_mul, zero_add]
    exact card_le_univ _

/-- Cross multiplication encodes a fraction at most 2^(-k), without rounding. -/
theorem forced_prefix {a : A} {b : B} {j k : ℕ}
    (bits : Fintype.card A = 2 ^ j) (budget : j ≤ k)
    (hit : lexRank a b * 2 ^ k ≤ Fintype.card (A × B)) : ∀ x, a ≤ x := by
  apply (first_block a b).mp
  rw [Fintype.card_prod, bits, mul_comm (2 ^ j)] at hit
  exact Nat.le_of_mul_le_mul_right
    (hit.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) budget)))
    (Nat.pow_pos (by decide))

omit [Fintype A] [Fintype B] in
/-- Splitting the prefix again: both components of a least pair are least. -/
theorem split_minimum {a : A} {b : B}
    (h : ∀ p : A × B, toLex (a, b) ≤ toLex p) :
    (∀ x, a ≤ x) ∧ (∀ y, b ≤ y) := by
  constructor
  · intro x
    exact (Prod.Lex.le_iff'.mp (h (x, b))).1
  · intro y
    exact (Prod.Lex.le_iff'.mp (h (a, y))).2 rfl

/-- Minimizing an arbitrary sample containing a hit selects the canonical prefix. -/
theorem sample_prefix {a₀ : A} (least : ∀ x, a₀ ≤ x) {j k : ℕ}
    (bits : Fintype.card A = 2 ^ j) (budget : j ≤ k)
    (sample : Finset (Lex (A × B))) (hne : sample.Nonempty)
    (hit : ∃ a b, toLex (a, b) ∈ sample ∧ lexRank a b * 2 ^ k ≤ Fintype.card (A × B)) :
    (ofLex (sample.min' hne)).1 = a₀ := by
  obtain ⟨a, b, hmem, hr⟩ := hit
  have le : (ofLex (sample.min' hne)).1 ≤ a :=
    (Prod.Lex.le_iff'.mp (min'_le sample _ hmem)).1
  exact le_antisymm (le.trans (forced_prefix bits budget hr a₀)) (least _)

end Product

/-- An aggregate budget for all scales through 2^m. Unused scales may cost zero. -/
theorem cumulative_cost (cost : ℕ → ℕ) (C m : ℕ) (h : ∀ i, cost i ≤ C * 2 ^ i) :
    (∑ i ∈ range (m + 1), cost i) + C ≤ 2 * C * 2 ^ m := by
  induction m with
  | zero => simpa [two_mul] using Nat.add_le_add_right (h 0) C
  | succ m ih =>
    rw [sum_range_succ]
    have step := h (m + 1)
    rw [pow_succ] at step ⊢
    linarith

/-- The largest dyadic scale satisfying the conservative cutoff fits the order. -/
theorem scale_budget (cost : ℕ → ℕ) {C m k N : ℕ} (hc : 1 ≤ C)
    (h : ∀ i, cost i ≤ C * 2 ^ i) (fit : 2 * C * 2 ^ m ≤ k)
    (next : k < 2 * C * 2 ^ (m + 1)) (hk : k ≤ N) :
    (∑ i ∈ range (m + 1), cost i) ≤ k ∧ 2 ^ m ≤ N ∧ k < 4 * C * 2 ^ m := by
  have total := cumulative_cost cost C m h
  have lower := Nat.mul_le_mul_right (2 ^ m) (show 1 ≤ 2 * C by omega)
  rw [one_mul] at lower
  rw [pow_succ] at next
  exact ⟨by omega, by omega, by linarith⟩

private theorem square_le_pow (m : ℕ) (hm : 4 ≤ m) : m * m ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    nlinarith

/-- Stack code: one tag per instruction, four bits per operation, fixed-size pushes. -/
theorem coding_budget (m : ℕ) (hm : 256 ≤ m) :
    let s := 2 ^ m / m
    let q := m - 7
    m + s ≤ 2 ^ q ∧ (2 * s + 1) + 4 * s + (s + 1) * q ≤ 2 ^ m - 1 := by
  let s := 2 ^ m / m
  have small : m ≤ s := (Nat.le_div_iff_mul_le (by omega)).mpr (square_le_pow m (by omega))
  have cap : s * m ≤ 2 ^ m := Nat.div_mul_le_self _ _
  have narrow : s * 256 ≤ 2 ^ m := (Nat.mul_le_mul_left s hm).trans cap
  have shift : 2 ^ (m - 7) * 128 = 2 ^ m := by
    calc
      _ = 2 ^ (m - 7) * 2 ^ 7 := by rfl
      _ = 2 ^ m := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
  change m + s ≤ 2 ^ (m - 7) ∧ (2 * s + 1) + 4 * s + (s + 1) * (m - 7) ≤ 2 ^ m - 1
  constructor
  · omega
  · have adjust := congrArg (fun u => (s + 1) * u) (Nat.sub_add_cancel (show 7 ≤ m by omega))
    change (s + 1) * (m - 7 + 7) = (s + 1) * m at adjust
    have bound : (2 * s + 1) + 4 * s + (s + 1) * (m - 7) + 1 ≤ 2 ^ m := by
      linarith
    omega

#print axioms rank_formula
#print axioms first_block
#print axioms forced_prefix
#print axioms split_minimum
#print axioms sample_prefix
#print axioms cumulative_cost
#print axioms scale_budget
#print axioms coding_budget

end RankPrefixes
