module

public import Separators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Pi
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Ring

@[expose] public section
namespace MonoidRestrictions.RankScale
open Finset Separators

variable {I P M : Type} [Monoid M] [DecidableEq M] [Fintype M]

/-- Change the owner once, hence at every occurrence in every list. -/
def flip [DecidableEq I] (i : I) : Equiv.Perm (I → Bool) where
  toFun x j := if j = i then !x j else x j
  invFun x j := if j = i then !x j else x j
  left_inv x := by funext j; by_cases h : j = i <;> simp [h]
  right_inv x := by funext j; by_cases h : j = i <;> simp [h]

/-- Blocks are indexed by the positions they contain. Nesting is literal
factorization, not a probabilistic hypothesis about ranks. -/
def Nested (B : (I → Bool) → ℕ → P → M) (J : ℕ) : Prop :=
  ∀ x j, j < J → ∀ p, ∃ u v, B x (j+1) p = u * B x j p * v

def drop (B : (I → Bool) → ℕ → P → M) (x : I → Bool) (j : ℕ) (p : P) :=
  rank (B x j p) - rank (B x (j+1) p)

variable {B : (I → Bool) → ℕ → P → M} {J : ℕ}

theorem monotone (h : Nested B J) (x : I → Bool) {j : ℕ} (hj : j < J) (p : P) :
    rank (B x (j+1) p) ≤ rank (B x j p) := by
  obtain ⟨u,v,e⟩ := h x j hj p
  rw [e]
  exact (left _ _).trans (right _ _)

theorem telescope (h : Nested B J) (x : I → Bool) (p : P) :
    (∑ j ∈ range J, drop B x j p) ≤ Fintype.card M := by
  have eq (k : ℕ) (hk : k ≤ J) :
      (∑ j ∈ range k, drop B x j p) + rank (B x k p) = rank (B x 0 p) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ,add_assoc,drop,Nat.sub_add_cancel (monotone h x hk p)]
      exact ih (by omega)
  exact (Nat.le_add_right _ (rank (B x J p))).trans ((eq J le_rfl).le.trans (card_le_univ _))

variable [DecidableEq I] [Fintype I] [Fintype P]

/-- The neighbour permutation moves a position, but the assignment
permutation depends on the original position, not its neighbour. -/
private theorem shifted (h : Nested B J) (move : ℕ → Equiv.Perm P)
    (change : P → Equiv.Perm (I → Bool)) :
    (∑ j ∈ range J, ∑ x, ∑ p, drop B (change p x) j (move j p)) ≤
      Fintype.card (I → Bool) * (Fintype.card P * Fintype.card M) := by
  have step (j : ℕ) : (∑ x, ∑ p, drop B (change p x) j (move j p)) =
      ∑ x, ∑ p, drop B x j p := by
    rw [sum_comm]
    calc
      _ = ∑ p, ∑ x, drop B x j (move j p) :=
        sum_congr rfl fun p _ => Equiv.sum_comp (change p) (fun x => drop B x j (move j p))
      _ = _ := by rw [sum_comm]; exact sum_congr rfl fun x _ => Equiv.sum_comp (move j) (drop B x j)
  simp_rw [step]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ : I → Bool, ∑ _ : P, Fintype.card M := by
      apply sum_le_sum; intro x _; rw [sum_comm]
      exact sum_le_sum fun p _ => telescope h x p
    _ = _ := by simp

def charge (B : (I → Bool) → ℕ → P → M) (owner : P → I)
    (l r : ℕ → Equiv.Perm P) (j : ℕ) (x : I → Bool) (p : P) :=
  drop B x j (l j p) + drop B x j (r j p) +
  drop B (flip (owner p) x) j (l j p) + drop B (flip (owner p) x) j (r j p)

theorem four_tests (h : Nested B J) (owner : P → I) (l r : ℕ → Equiv.Perm P) :
    (∑ j ∈ range J, ∑ x, ∑ p, charge B owner l r j x p) ≤
      Fintype.card (I → Bool) * (4 * Fintype.card P * Fintype.card M) := by
  simp only [charge,sum_add_distrib]
  have a := shifted h l (fun _ => Equiv.refl _)
  have b := shifted h r (fun _ => Equiv.refl _)
  have c := shifted h l (fun p => flip (owner p))
  have d := shifted h r (fun p => flip (owner p))
  exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add a b) c) d).trans_eq (by ring)

end MonoidRestrictions.RankScale
