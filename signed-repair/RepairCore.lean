module
public import SignedRepair
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Option
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace SignedRepair
open Finset

abbrev Row (I : Type) := Bool × Bool × Finset I
abbrev Bit (I : Type) := Bool ⊕ I
abbrev Coord (I : Type) := Option (Bit I)
abbrev Vec (I : Type) := Coord I × Coord I → ℝ

variable {I : Type} [DecidableEq I]

def lookup (r : Row I) : Bit I → Bool
  | .inl false => r.1
  | .inl true => r.2.1
  | .inr i => decide (i ∈ r.2.2)

def x (r : Row I) : Coord I → ℝ
  | none => 1
  | some i => if lookup r i then 1 else 0

def e (r : Row I) : Vec I := fun ij => x r ij.1 * x r ij.2

def unitBit (i : I) (j : Coord I) : ℝ := if j = some (.inr i) then 1 else 0

theorem x_insert (a b : Bool) (S : Finset I) (i : I) (hi : i ∉ S) (j : Coord I) :
    x (a,b,insert i S) j = x (a,b,S) j + unitBit i j := by
  rcases j with _ | (d | j)
  · simp [x, unitBit]
  · cases d <;> simp [x, unitBit, lookup] <;> rfl
  · by_cases h : j = i
    · subst j; simp [x, lookup, unitBit, hi]
    · simp [x, lookup, unitBit, h]

theorem x_set (a b : Bool) (S : Finset I) (j : Coord I) :
    x (a,b,S) j = x (a,b,∅) j + ∑ i ∈ S, unitBit i j := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => rw [x_insert a b S i hi, ih, sum_insert hi]; ring

variable [Fintype I]

/-- The orientation is irrelevant for symmetric charges. -/
def before (i j : I) : Prop := Fintype.equivFin I i < Fintype.equivFin I j
instance (i j : I) : Decidable (before i j) := by unfold before; infer_instance

def pairs (q : I → I → ℕ) (S : Finset I) : ℕ :=
  ∑ i ∈ S, ∑ j ∈ S, if before i j then q i j else 0

theorem pairs_insert (q : I → I → ℕ) (hs : ∀ i j, q i j = q j i)
    (i : I) (S : Finset I) (hi : i ∉ S) :
    pairs q (insert i S) = pairs q S + ∑ j ∈ S, q i j := by
  let f (i j : I) := if before i j then q i j else 0
  have h : (∑ j ∈ S, q i j) = ∑ j ∈ S, (f i j + f j i) := by
    apply sum_congr rfl
    intro j hj
    have hn : Fintype.equivFin I i ≠ Fintype.equivFin I j :=
      fun he => hi ((Fintype.equivFin I).injective he ▸ hj)
    rcases lt_or_gt_of_ne hn with l | l
    · simp [f, before, l, not_lt.mpr l.le]
    · simp [f, before, l, not_lt.mpr l.le, hs i j]
  have hz : f i i = 0 := by simp [f, before]
  change (∑ j ∈ insert i S, ∑ k ∈ insert i S, f j k) = (∑ j ∈ S, ∑ k ∈ S, f j k) + _
  rw [h]
  simp only [sum_insert hi, hz, sum_add_distrib]
  omega

omit [DecidableEq I] in
theorem pairs_mono (q : I → I → ℕ) {S U : Finset I} (h : S ⊆ U) : pairs q S ≤ pairs q U := by
  unfold pairs
  exact (sum_le_sum fun _ _ => sum_le_sum_of_subset h).trans (sum_le_sum_of_subset h)

omit [DecidableEq I] in
theorem pairs_zero (q : I → I → ℕ) (S : Finset I)
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → q i j = 0) : pairs q S = 0 := by
  apply sum_eq_zero
  intro i hi
  apply sum_eq_zero
  intro j hj
  split
  · exact h i hi j hj (by rintro rfl; simp [before] at *)
  · rfl

structure Game (I : Type) where
  K : ℕ
  w : I → ℕ
  q : I → I → ℕ
  symm : ∀ i j, q i j = q j i
  diag : ∀ i, q i i = 0

namespace Game
variable (G : Game I)

def W (S : Finset I) := ∑ i ∈ S, G.w i
def Q := pairs G.q
def M := G.W univ + G.Q univ
def B := 3 * G.W univ + G.Q univ + G.K

def score (r : Row I) : ℝ :=
  (1 - x r (some (.inl false)) - x r (some (.inl true))) * (G.W r.2.2 : ℝ) +
  (G.K : ℝ) * x r (some (.inl false)) * x r (some (.inl true)) + G.Q r.2.2

def z : Row I := (false,false,univ)

theorem score_z : G.score z = G.M := by simp [score, z, x, lookup, M]

theorem score_top (S : Finset I) : G.score (true,true,S) = (G.K : ℝ) - G.W S + G.Q S := by
  simp [score, x, lookup]; ring

theorem qins (i : I) (S : Finset I) (hi : i ∉ S) :
    G.Q (insert i S) = G.Q S + ∑ j ∈ S, G.q i j := pairs_insert _ G.symm i S hi

omit [DecidableEq I] in
@[simp] theorem Q_empty : G.Q ∅ = 0 := by simp [Q, pairs]
@[simp] theorem Q_one (i : I) : G.Q {i} = 0 := by rw [← insert_empty_eq, G.qins _ _ (notMem_empty _)]; simp

theorem Q_two (i j : I) (h : i ≠ j) : G.Q {i,j} = G.q i j := by
  rw [G.qins _ _ (by simp [h])]; simp

theorem Q_three (i j k : I) (h : i ≠ j) (h' : i ≠ k) (h'' : j ≠ k) :
    G.Q {i,j,k} = G.q j k + (G.q i j + G.q i k) := by
  rw [G.qins _ _ (by simp [h,h']), G.Q_two j k h'', sum_insert (by simp [h'']), sum_singleton]

/-- Subtract the exceptional coordinate, obtaining a quadratic vector in the
    tight hyperplane. In particular F(11,s) and F(11,empty) coincide. -/
def F (U : Vec I) (r : Row I) : Vec I := fun t => e r t - G.score r * U t

def L (U : Vec I) (a b : Bool) (i : I) := G.F U (a,b,{i}) - G.F U (a,b,∅)

def P (U : Vec I) (i j : I) : Vec I := fun t =>
  unitBit i t.1 * unitBit j t.2 + unitBit j t.1 * unitBit i t.2 - G.q i j * U t

theorem F_ins (U : Vec I) (a b : Bool) (i : I) (S : Finset I) (hi : i ∉ S) :
    G.F U (a,b,insert i S) = G.F U (a,b,S) + G.L U a b i + ∑ j ∈ S, G.P U i j := by
  funext t
  have hw : G.W (insert i S) = G.w i + G.W S := sum_insert hi
  have he : G.W ∅ = 0 := by simp [W]
  have ho : G.W {i} = G.w i := by simp [W]
  have hx (k : Coord I) : x (a,b,{i}) k = x (a,b,∅) k + unitBit i k :=
    x_insert a b ∅ i (notMem_empty _) k
  have hc (d : Bool) (V : Finset I) : x (a,b,V) (some (.inl d)) = x (I := I) (a,b,∅) (some (.inl d)) := by cases d <;> rfl
  rw [Pi.add_apply, Finset.sum_apply]
  simp only [L, Pi.add_apply, Pi.sub_apply, F, e, P, score, hc, hw, he, ho,
    G.qins i S hi, Q_empty, Q_one, x_insert a b S i hi, hx, Nat.cast_add, Nat.cast_zero,
    Nat.cast_sum, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
  rw [x_set a b S t.1, x_set a b S t.2]
  ring

theorem L_mix (U : Vec I) (i : I) :
    G.L U false false i = G.L U false true i + G.L U true false i - G.L U true true i := by
  funext t
  have hx (a b : Bool) (k : Coord I) : x (a,b,{i}) k = x (a,b,∅) k + unitBit i k :=
    x_insert a b ∅ i (notMem_empty _) k
  have hc (a b d : Bool) (V : Finset I) : x (a,b,V) (some (.inl d)) = x (I := I) (a,b,∅) (some (.inl d)) := by cases d <;> rfl
  have hm (k : Coord I) : x (false,false,∅) k =
      x (false,true,∅) k + x (true,false,∅) k - x (true,true,∅) k := by
    rcases k with _ | ((_ | _) | i) <;> simp [x, lookup]
  simp only [L, Pi.sub_apply, Pi.add_apply, F, e, score, hc, hx, W, sum_singleton,
    sum_empty, Q_empty, Q_one, Nat.cast_zero, hm]
  simp only [x, lookup, ite_true, Bool.false_eq_true, ite_false]
  ring
end Game
end SignedRepair
