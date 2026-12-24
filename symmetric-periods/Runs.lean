module

public import Chart
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Tactic.Group

@[expose] public section
namespace SymmetricPeriods.Run
open Finset
noncomputable section

inductive Slot (I G : Type) where
  | fixed (b : G)
  | switch (i : I) (b a : G)

variable {I G : Type} [Group G]

def base : List (Slot I G) → G
  | [] => 1
  | .fixed b :: l | .switch _ b _ :: l => b * base l

/-- Compute each change in the original suffix coordinates, even at a
    site occurring several times. Fixed factors still affect the suffix. -/
def changes : List (Slot I G) → List (I × G)
  | [] => []
  | .fixed _ :: l => changes l
  | .switch i b a :: l => (i, (base l)⁻¹ * b⁻¹ * a * base l) :: changes l

variable [DecidableEq I]

def value (B : Finset I) : List (Slot I G) → G
  | [] => 1
  | .fixed b :: l => b * value B l
  | .switch i b a :: l => (if i ∈ B then a else b) * value B l

def correction (B : Finset I) : List (I × G) → G
  | [] => 1
  | (i, x) :: l => (if i ∈ B then x else 1) * correction B l

theorem normalize (B : Finset I) (l : List (Slot I G)) :
    value B l = base l * correction B (changes l) := by
  induction l with
  | nil => simp [value, base, changes, correction]
  | cons s l ih =>
    cases s with
    | fixed b => rw [value, changes, base, ih, mul_assoc]
    | switch i b a =>
      rw [value, changes, base, correction, ih]
      by_cases hi : i ∈ B <;> simp only [hi, ite_true, ite_false] <;> group

def weight : List (I × G) → I → ℕ
  | [], _ => 0
  | (i, x) :: l, j => by
    classical
    exact (if j = i then (if x = 1 then 0 else 1) else 0) + weight l j

/-- A site needs to agree with a pick only where its increment is nonidentity. -/
def accepts (l : List (I × G)) (z : G) (i : I) : Prop :=
  ∀ x, (i,x) ∈ l → x = 1 ∨ x = z

private theorem powers (B : Finset I) (l : List (I × G)) (z : G)
    (ok : ∀ i ∈ B, accepts l z i) : correction B l = z ^ (∑ i ∈ B, weight l i) := by
  classical
  induction l with
  | nil => simp [correction, weight]
  | cons s l ih =>
    obtain ⟨j, x⟩ := s
    have tail := ih fun i hi a ha => ok i hi a (List.mem_cons_of_mem _ ha)
    simp only [correction, weight, sum_add_distrib, sum_ite_eq', pow_add, tail]
    by_cases hj : j ∈ B
    · rcases ok j hj x List.mem_cons_self with hx | hx
      · simp [hj, hx]
      · by_cases one : x = 1
        · simp [hj, one]
        · simp [hj, one, ← hx]
    · simp [hj]

theorem aggregate (B : Finset I) (l : List (Slot I G)) (z : G)
    (ok : ∀ i ∈ B, accepts (changes l) z i) :
    value B l = base l * z ^ ((∑ i ∈ B, weight (changes l) i) % orderOf z) := by
  rw [normalize, powers B _ z ok, pow_mod_orderOf]

/-- Charge one measurement per run, even with different groups, constant
    runs, repeated owners and an arbitrary nonlinear decoder of the tuple. -/
theorem size {J A : Type} [DecidableEq J] [Fintype J] [Fintype A]
    {H : A → Type} [∀ a, Group (H a)] {p q : ℕ}
    (hp : 0 < p) (pos : 0 < q) (cop : Nat.Coprime q p)
    (f : ZMod p → Bool) (live : ∃ x y, f x ≠ f y) (e : Equiv.Perm (ZMod p))
    (run : ∀ a, List (Slot I (H a))) (z : ∀ a, H a) (orders : ∀ a, z a ^ q = 1)
    (j : J ↪ I) (ok : ∀ a i, accepts (changes (run a)) (z a) (j i))
    (g : (∀ a, H a) → Bool)
    (decode : ∀ B : Finset J, f (e ↑B.card) = g (fun a => value (B.map j) (run a))) :
    Fintype.card J < q*(q*Fintype.card A+1)+(p-1) := by
  apply chart_size hp pos cop f live e (fun a => orderOf (z a))
    (fun a => orderOf_dvd_of_pow_eq_one (orders a))
    (fun a i => weight (changes (run a)) (j i)) (fun y => g fun a => base (run a) * z a ^ y a)
  intro B
  rw [decode]
  apply congrArg g
  funext a
  have good : ∀ i ∈ B.map j, accepts (changes (run a)) (z a) i := by
    intro i hi
    obtain ⟨k, _, rfl⟩ := mem_map.mp hi
    exact ok a k
  rw [aggregate _ _ _ good, sum_map]

end
end SymmetricPeriods.Run
