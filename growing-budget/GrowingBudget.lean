module
import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-! Accounting for the pruned tree of segment groups. A stopped subtree is
represented by one tip. Only expanded owners are charged to `owners`. -/
namespace GrowingBudget

inductive Tree where
  | tip (score : ℕ) (deleted : Bool)
  | fork (score : ℕ) (owned : Bool) (left right : Tree)

namespace Tree

def score : Tree → ℕ
  | tip c _ | fork c _ _ _ => c

def deletions : Tree → ℕ
  | tip _ d => d.toNat
  | fork _ _ l r => l.deletions + r.deletions

def owners : Tree → ℕ
  | tip _ _ => 0
  | fork _ o l r => l.owners + r.owners + o.toNat

/-- `rate` is the local penalty per deletion plus one. An expansion needs
an owner or a deleted descendant. The height is an upper bound. -/
def Valid (rate : ℕ) : ℕ → Tree → Prop
  | _, tip c _ => c ≤ 2
  | 0, fork _ _ _ _ => False
  | h+1, fork c o l r =>
      Valid rate h l ∧ Valid rate h r ∧
      1 ≤ o.toNat + (l.deletions + r.deletions) ∧
      c ≤ l.score + r.score + rate * (l.deletions + r.deletions + 1)

/-- Coefficient-one recursion, with the depth charge paid only on paths
from deleted tips. No assumption of balance of the pruned tree is needed. -/
theorem account (rate h : ℕ) (t : Tree) (ok : Valid rate h t) :
    t.score ≤ 2 + (rate+2) * t.owners + (2*rate+2) * h * t.deletions := by
  induction t generalizing h with
  | tip c d =>
    cases h <;> simp only [Valid] at ok <;> exact ok.trans (by simp [owners])
  | fork c o l r il ir =>
    cases h with
    | zero => exact False.elim ok
    | succ h =>
      obtain ⟨hl,hr,paid,step⟩ := ok
      have charge := Nat.mul_le_mul_left (rate+2) paid
      simp only [score, owners, deletions]
      nlinarith only [step, charge, il h hl, ir h hr]

/-- With the paper's depth and owner caps, the truncated root score
cannot reach the truncation level. -/
theorem below_cap (s D : ℕ) (pos : 1 ≤ D) (t : Tree)
    (ok : Valid (16*s) s t) (ho : t.owners ≤ D*(s+1)) (hd : t.deletions ≤ D) :
    t.score < 128*D*(s+1)^2 := by
  have o := Nat.mul_le_mul_left (16*s+2) ho
  have d := Nat.mul_le_mul_left ((2*(16*s)+2)*s) hd
  nlinarith only [account (16*s) s t ok, o, d, pos, Nat.zero_le (D*s), Nat.zero_le (D*s^2)]
end Tree

open Finset
/-- A single deletion mask serves the stated fraction of pairs. The
assignment may depend on the input as well as the live coordinate. -/
theorem fix_mask {X R : Type} [DecidableEq R] (good : Finset X) (masks : Finset R)
    (assign : X → R) (cover : ∀ x ∈ good, assign x ∈ masks) (pos : masks.Nonempty) :
    ∃ r ∈ masks, good.card ≤ masks.card * (good.filter fun x => assign x = r).card := by
  let count := fun r => (good.filter fun x => assign x = r).card
  obtain ⟨r,hr,big⟩ := exists_max_image masks count pos
  refine ⟨r,hr,?_⟩
  calc
    good.card = ∑ x ∈ good, ∑ y ∈ masks, if assign x = y then 1 else (0 : ℕ) := by
      have unit : ∀ x ∈ good, (∑ y ∈ masks, if assign x = y then 1 else (0 : ℕ)) = 1 := by
        intro x hx
        simp [cover x hx]
      rw [sum_congr rfl unit]
      simp
    _ = ∑ y ∈ masks, count y := by rw [sum_comm]; simp [count]
    _ ≤ ∑ _y ∈ masks, count r := sum_le_sum big
    _ = _ := by simp [count]

#print axioms Tree.account
#print axioms Tree.below_cap
#print axioms fix_mask
end GrowingBudget
