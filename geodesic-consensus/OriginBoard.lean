module

public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Tauto

@[expose] public section

namespace GeodesicConsensus.OriginBoard
open Finset

/-- The three indices label complementary pairs of two-subsets of a four-set.
The Boolean chooses a side. Using opposite sides in one coordinate forces
identical choices (including the side) in the other coordinate. -/
abbrev Board := Fin 3 → Fin 3 → Bool → Bool → Bool

structure Compatible (B : Board) : Prop where
  row : ∀ i j j' u v v', B i j u v → B i j' (!u) v' → j = j' ∧ v = v'
  col : ∀ i i' j u u' v, B i j u v → B i' j u' (!v) → i = i' ∧ u = u'

def count (B : Board) (i j : Fin 3) : ℕ :=
  (B i j false false).toNat + (B i j false true).toNat +
  (B i j true false).toNat + (B i j true true).toNat

private def load (f : Fin 3 → ℕ) (j : Fin 3) :=
  if f j = 0 then 0 else if ∀ k, k ≠ j → f k = 0 then 3 else 1

private lemma budget (f : Fin 3 → ℕ) : ∑ j, load f j ≤ 3 := by
  by_cases h : ∃ j, ∀ k, k ≠ j → f k = 0
  · obtain ⟨j,hj⟩ := h
    rw [sum_eq_single j]
    · unfold load; split_ifs <;> decide
    · intro k _ ne; simp [load,hj k ne]
    · simp
  · push Not at h
    calc
      _ ≤ ∑ _j : Fin 3, 1 := by
        apply sum_le_sum; intro j _
        obtain ⟨k,ne,hk⟩ := h j
        have bad : ¬∀ l, l ≠ j → f l = 0 := fun g => hk (g k ne)
        simp [load,bad]; split <;> decide
      _ = 3 := by simp

variable {B : Board}

private lemma rigid (h : Compatible B) (i j : Fin 3) (v : Bool)
    (a : B i j false v) (b : B i j true v) :
    ∀ k, k ≠ j → count B i k = 0 := by
  intro k ne
  have z (u w : Bool) : B i k u w = false := by
    cases e : B i k u w with
    | false => rfl
    | true =>
      cases u
      · exact (ne (h.row i k j false w v e b).1).elim
      · exact (ne (h.row i k j true w v e a).1).elim
  simp [count,z]

private def transpose (B : Board) : Board := fun i j u v => B j i v u

private lemma capacity (h : Compatible B) (i j : Fin 3) :
    2 * count B i j ≤ load (count B i) j + load (fun k => count B k j) i := by
  have trans : Compatible (transpose B) := ⟨fun i j k u v w => h.col j k i v w u,
    fun i k j u w v => h.row j i k v u w⟩
  have vert (u : Bool) (a : B i j u false) (b : B i j u true) :
      ∀ k, k ≠ i → count B k j = 0 := by
    intro k ne
    have e := rigid trans j i u a b k ne
    unfold count transpose at e; unfold count; omega
  have pos (f : Fin 3 → ℕ) (k : Fin 3) (e : f k ≠ 0) : 1 ≤ load f k := by
    unfold load; split_ifs <;> omega
  by_cases zero : count B i j = 0
  · rw [zero]; omega
  have r := pos (count B i) j zero
  have c := pos (fun k => count B k j) i zero
  have d₁ (a : B i j false false) (b : B i j true true) : False :=
    Bool.false_ne_true (h.row i j j false false true a b).2
  have d₂ (a : B i j false true) (b : B i j true false) : False :=
    Bool.false_ne_true (h.row i j j false true false a b).2.symm
  have row (v : Bool) (a : B i j false v) (b : B i j true v) : load (count B i) j = 3 := by
    simp [load,zero]
    exact rigid h i j v a b
  have col (u : Bool) (a : B i j u false) (b : B i j u true) : load (fun k => count B k j) i = 3 := by
    simp [load,zero]
    exact vert u a b
  conv_lhs => unfold count
  cases a : B i j false false <;> cases b : B i j false true <;>
    cases c' : B i j true false <;> cases d : B i j true true <;>
    simp only [Bool.toNat_false,Bool.toNat_true] <;>
    first | omega | exact (d₁ a d).elim | exact (d₂ b c').elim |
      (have := row false a c'; omega) | (have := row true b d; omega) |
      (have := col false a b; omega) | (have := col true c' d; omega)

theorem nine (h : Compatible B) : ∑ i, ∑ j, count B i j ≤ 9 := by
  have e := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) (fun j _ => capacity h i j))
  simp only [← mul_sum,sum_add_distrib] at e
  have r := sum_le_sum (s := univ) (fun i _ => budget (count B i))
  have c := sum_le_sum (s := univ) (fun j _ => budget (fun i => count B i j))
  rw [sum_comm] at c
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at r c
  omega

/-- Six unordered pairs of rows. For each, count pairs of common columns. -/
def squares (f : Fin 4 → Fin 4 → ℕ) :=
  f 0 1 + f 0 2 + f 0 3 + f 1 2 + f 1 3 + f 2 3

private def cap (a b : ℕ) := (min a b).choose 2

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem lengths : ∀ a b c d : Fin 5,
    min 9 (cap a b + cap a c + cap a d + cap b c + cap b d + cap c d) ≤
      a.val + b.val + c.val + d.val := by decide

/-- At most nine distinct 2×2 squares cover at least as many cells as there
are squares. Count all squares contained in the union, including incidental ones. -/
theorem area (R : Fin 4 → Finset (Fin 4)) :
    min 9 (squares fun i j => ((R i ∩ R j).card).choose 2) ≤
      (R 0).card + (R 1).card + (R 2).card + (R 3).card := by
  have bound (i : Fin 4) : (R i).card < 5 := by
    have h := card_le_univ (R i); rw [Fintype.card_fin] at h; omega
  have one (i j : Fin 4) : ((R i ∩ R j).card).choose 2 ≤ cap (R i).card (R j).card := by
    apply Nat.choose_le_choose
    exact le_min (card_le_card inter_subset_left) (card_le_card inter_subset_right)
  apply le_trans _ (lengths ⟨_,bound 0⟩ ⟨_,bound 1⟩ ⟨_,bound 2⟩ ⟨_,bound 3⟩)
  apply min_le_min le_rfl
  unfold squares
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (one 0 1) (one 0 2)) (one 0 3)) (one 1 2)) (one 1 3)) (one 2 3)

end GeodesicConsensus.OriginBoard
