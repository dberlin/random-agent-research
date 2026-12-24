module

public import OriginBoard
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace GeodesicConsensus.OriginBoard
open Finset

/-- Coordinates in a row or column pair omitted by a two-swap. -/
def ends : Fin 3 → Bool → Fin 4 × Fin 4
  | 0, false => (0,1)
  | 0, true => (2,3)
  | 1, false => (0,2)
  | 1, true => (1,3)
  | 2, false => (0,3)
  | 2, true => (1,2)

def sides (i : Fin 3) (u : Bool) : Finset (Fin 4) := {(ends i u).1,(ends i u).2}

private def flag (S : Finset (Fin 4)) (i : Fin 4) : ℕ := if i ∈ S then 1 else 0

private lemma total (S : Finset (Fin 4)) :
    S.card = flag S 0 + flag S 1 + flag S 2 + flag S 3 := by
  have e : ∑ i, flag S i = S.card := by
    simp [flag]
  rw [← e]
  simp [Fin.sum_univ_succ,add_assoc]

private lemma six (S : Finset (Fin 4)) :
    (S.card).choose 2 = ∑ j, (flag S (ends j false).1 * flag S (ends j false).2 +
      flag S (ends j true).1 * flag S (ends j true).2) := by
  rw [total]
  simp only [Fin.sum_univ_succ]
  change _ = flag S 0 * flag S 1 + flag S 2 * flag S 3 +
    (flag S 0 * flag S 2 + flag S 1 * flag S 3 + (flag S 0 * flag S 3 + flag S 1 * flag S 2 + 0))
  unfold flag
  split_ifs <;> decide

/-- Each occupied double move excludes all four single moves disjoint from it. -/
def Covered (B : Board) (R : Fin 4 → Finset (Fin 4)) :=
  ∀ i j u v, B i j u v → ∀ x ∈ sides i u, sides j v ⊆ R x

variable {B : Board} {R : Fin 4 → Finset (Fin 4)}

private def amount (B : Board) (i : Fin 3) (u : Bool) :=
  ∑ j, ((B i j u false).toNat + (B i j u true).toNat)

private lemma common (cov : Covered B R) (i : Fin 3) (u : Bool) :
    amount B i u ≤ ((R (ends i u).1 ∩ R (ends i u).2).card).choose 2 := by
  let S := R (ends i u).1 ∩ R (ends i u).2
  have h (j : Fin 3) (v : Bool) : (B i j u v).toNat ≤ flag S (ends j v).1 * flag S (ends j v).2 := by
    cases e : B i j u v with
    | false => exact Nat.zero_le _
    | true =>
      have sub : sides j v ⊆ S := subset_inter (cov i j u v e _ (by simp [sides]))
        (cov i j u v e _ (by simp [sides]))
      have a : (ends j v).1 ∈ S := sub (by simp [sides])
      have b : (ends j v).2 ∈ S := sub (by simp [sides])
      simp [flag,a,b]
  rw [six]
  exact sum_le_sum fun j _ => Nat.add_le_add (h j false) (h j true)

private lemma all_squares (cov : Covered B R) :
    ∑ i, ∑ j, count B i j ≤ squares fun x y => ((R x ∩ R y).card).choose 2 := by
  have rows (i : Fin 3) : ∑ j, count B i j = amount B i false + amount B i true := by
    unfold amount
    rw [← sum_add_distrib]
    apply sum_congr rfl; intro j _; simp only [count,add_assoc]
  let f := fun x y => ((R x ∩ R y).card).choose 2
  calc
    _ ≤ ∑ i : Fin 3, (f (ends i false).1 (ends i false).2 + f (ends i true).1 (ends i true).2) := by
      apply sum_le_sum; intro i _; rw [rows]
      exact Nat.add_le_add (common cov i false) (common cov i true)
    _ = _ := by
      simp only [Fin.sum_univ_succ]
      change f 0 1 + f 2 3 + (f 0 2 + f 1 3 + (f 0 3 + f 1 2 + 0)) = squares f
      unfold squares; omega

def singles (R : Fin 4 → Finset (Fin 4)) := ∑ i, (4 - (R i).card)

theorem isolated (h : Compatible B) (cov : Covered B R) :
    1 + singles R + (∑ i, ∑ j, count B i j) ≤ 17 := by
  have le := (le_min (nine h) (all_squares cov)).trans (area R)
  have cells (i : Fin 4) : (R i).card ≤ 4 := by simpa using card_le_univ (R i)
  unfold singles
  simp only [Fin.sum_univ_succ]
  change 1 + ((4 - (R 0).card) + ((4 - (R 1).card) + ((4 - (R 2).card) + (4 - (R 3).card + 0)))) +
    (∑ i, ∑ j, count B i j) ≤ 17
  have h₀ := cells 0; have h₁ := cells 1; have h₂ := cells 2; have h₃ := cells 3
  omega

end GeodesicConsensus.OriginBoard
