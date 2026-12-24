module

public import RankScale
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace MonoidRestrictions.RankScale
open Finset Separators

variable {I P M : Type} [DecidableEq I] [Fintype I] [Fintype P]
    [Monoid M] [DecidableEq M] [Fintype M]
    {B : (I → Bool) → ℕ → P → M} {J t : ℕ}

/-- Gap exclusions are chosen without knowing the assignment. The flip
is still evaluated at the original owner of each instruction. -/
private theorem choose (h : Nested B J) (pos : 0 < J) (owner : P → I)
    (l r : ℕ → Equiv.Perm P) (gap : ℕ → Finset I)
    (g : (∑ j ∈ range J, (gap j).card) ≤ t * Fintype.card I) :
    ∃ j < J, ∃ x, J * ((∑ p, charge B owner l r j x p) + (gap j).card) ≤
      4 * Fintype.card P * Fintype.card M + t * Fintype.card I := by
  let cost j x := (∑ p, charge B owner l r j x p) + (gap j).card
  let C := 4 * Fintype.card P * Fintype.card M + t * Fintype.card I
  have up : (∑ j ∈ range J, ∑ x, cost j x) ≤ Fintype.card (I → Bool) * C := by
    simp only [cost,sum_add_distrib,sum_const,card_univ,smul_eq_mul,← mul_sum]
    unfold C; rw [mul_add (Fintype.card (I → Bool))]
    exact Nat.add_le_add (four_tests h owner l r) (Nat.mul_le_mul_left _ g)
  by_contra! bad
  have lo : (∑ _j ∈ range J, ∑ _x : I → Bool, C) <
      ∑ j ∈ range J, ∑ x, J * cost j x :=
    sum_lt_sum_of_nonempty (nonempty_range_iff.mpr pos.ne') fun j hj =>
      sum_lt_sum_of_nonempty univ_nonempty fun x _ => bad j (mem_range.mp hj) x
  simp only [sum_const,card_univ,card_range,smul_eq_mul,← mul_sum] at lo
  exact (Nat.not_lt_of_le (Nat.mul_le_mul_left J up)) lo

private lemma numeric {m T Q E a : ℕ} (ht : 0 < t) (hq : 0 < Q)
    (pad : T ≤ 2*t*m) (edge : 16*t*E ≤ T)
    (price : 64*Q*t*a ≤ 4*T*Q + t*m) : 2*(a+E) ≤ m := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 64*Q*t by positivity)
  have p := Nat.mul_le_mul_right Q pad
  have e := Nat.mul_le_mul_right Q edge
  have q := Nat.mul_le_mul_left (t*m) hq
  nlinarith only [price,p,e,q,Nat.zero_le (t*m)]

/-- All four comparisons hold at *every* occurrence of each retained
owner. Edge and gap sets may overcount the sites they exclude. -/
theorem survival (h : Nested B J) (scales : J = 64 * Fintype.card M * t) (ht : 0 < t)
    (owner : P → I) (l r : ℕ → Equiv.Perm P) (edge gap : ℕ → Finset I)
    (pad : Fintype.card P ≤ 2*t*Fintype.card I)
    (e : ∀ j < J, 16*t*(edge j).card ≤ Fintype.card P)
    (g : (∑ j ∈ range J, (gap j).card) ≤ t * Fintype.card I) :
    ∃ j < J, ∃ (x : I → Bool) (S : Finset I), Fintype.card I ≤ 2 * S.card ∧
      (∀ i ∈ S, i ∉ edge j ∧ i ∉ gap j) ∧
      ∀ p, owner p ∈ S → ∀ q, q = l j p ∨ q = r j p →
        ∀ y, y = x ∨ y = flip (owner p) x → rank (B y j q) = rank (B y (j+1) q) := by
  have hq : 0 < Fintype.card M := Fintype.card_pos
  obtain ⟨j,hj,x,hx⟩ := choose h (by rw [scales]; positivity) owner l r gap g
  let c := charge B owner l r j x
  let fail := univ.filter fun p => 0 < c p
  let bad := (fail.image owner ∪ gap j) ∪ edge j
  have small : fail.card ≤ ∑ p, c p := by
    calc
      _ = ∑ _ ∈ fail, 1 := by simp
      _ ≤ ∑ p ∈ fail, c p := sum_le_sum fun _ hp => (mem_filter.mp hp).2
      _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  have count : bad.card ≤ ((∑ p, c p) + (gap j).card) + (edge j).card :=
    (card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans small) le_rfl)) le_rfl)
  rw [scales] at hx
  have half := numeric ht hq pad (e j hj) hx
  change 2 * ((∑ p, c p) + (gap j).card + (edge j).card) ≤ Fintype.card I at half
  refine ⟨j,hj,x,univ \ bad,?_,?_,?_⟩
  · rw [card_sdiff_of_subset (subset_univ _),card_univ]; omega
  · intro i hi
    have no := (mem_sdiff.mp hi).2
    simp only [bad,mem_union,not_or] at no
    exact ⟨no.2,no.1.2⟩
  · intro p hp q hq y hy
    have zero : c p = 0 := by
      by_contra ne
      have mem : p ∈ fail := mem_filter.mpr ⟨mem_univ _,Nat.pos_of_ne_zero ne⟩
      exact (mem_sdiff.mp hp).2 (mem_union_left _ (mem_union_left _ (mem_image_of_mem owner mem)))
    have le := monotone h y hj q
    simp only [c,charge,drop] at zero
    rcases hq with rfl|rfl <;> rcases hy with rfl|rfl <;> omega

end MonoidRestrictions.RankScale
