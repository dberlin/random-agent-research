module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Probes
noncomputable section
open Finset
open scoped Classical BigOperators

abbrev Table (X : Type) := X → Bool
abbrev Addr (n : ℕ) := Fin n → Bool
variable {X R : Type}

def bx (f g : Table X) : Table X := fun x => f x ^^ g x
def sg (b : Bool) : ℝ := if b then -1 else 1
def walsh (S : Finset X) (f : Table X) : ℝ := ∏ x ∈ S, sg (f x)

/-- Boolean polynomials, by the iterated finite-difference definition over GF(2). -/
def Degree : ℕ → (Table X → Bool) → Prop
  | 0, P => ∀ x y, P x = P y
  | d + 1, P => ∀ a, Degree d (fun x => P (bx x a) ^^ P x)

def Biased [Fintype R] (A : R → Table X) (ε : ℝ) : Prop :=
  ∀ S : Finset X, S.Nonempty → |𝔼 r, walsh S (A r)| ≤ ε

def Fools [Fintype R] [Fintype X] (d : ℕ) (A : R → Table X) (ε : ℝ) : Prop :=
  ∀ P, Degree d P → |(𝔼 r, sg (P (A r))) - (𝔼 x, sg (P x))| ≤ ε

inductive Gate (A : Set (Table X)) : Table X → Prop where
  | and {f g} : f ∈ A → g ∈ A → Gate A (fun x => f x && g x)
  | or {f g} : f ∈ A → g ∈ A → Gate A (fun x => f x || g x)
  | not {f} : f ∈ A → Gate A (fun x => !(f x))

/-- A step adds one wire, preserving all earlier wires. Output may stop early. -/
inductive Run : Set (Table X) → ℕ → Table X → Prop where
  | output {A s f} : f ∈ A → Run A s f
  | step {A s f g} : Gate A g → Run (insert g A) s f → Run A (s+1) f

def inputs (n : ℕ) : Set (Table (Addr n)) :=
  {f | (∃ b, f = fun _ => b) ∨ (∃ i, f = fun x => x i)}

def Small {n : ℕ} (s : ℕ) (f : Table (Addr n)) := Run (inputs n) s f

def Thin [Fintype R] (T : R → Table X) (B : ℕ) : Prop :=
  (∀ x, (𝔼 r, if T r x then (1 : ℝ) else 0) = 1 / (B : ℝ)^2) ∧
  (∀ x y, x ≠ y → (𝔼 r, if T r x && T r y then (1 : ℝ) else 0) ≤
    1 / (B : ℝ)^4 + 1 / (B : ℝ)^6)

def SparseBias [Fintype R] (M : R → Table X) (B : ℕ) : Prop :=
  ∀ S : Finset X, S.Nonempty → S.card ≤ B^3 → |𝔼 r, walsh S (M r)| ≤ 2 / (B : ℝ)

/-- The address is the coefficient vector of a binary polynomial. -/
def evalAddr {n : ℕ} {K : Type} [Field K] (t : K) (x : Addr n) : K :=
  ∑ i : Fin n, if x i then t ^ i.val else 0

/-- Each library entry is a one-argument lookup after evaluation. -/
def Entry {n : ℕ} {K : Type} [Field K] (f : Table (Addr n)) (t : K) : Prop :=
  ∃ g : K → Bool, ∀ x, f x = g (evalAddr t x)

inductive Tree (X : Type) where
  | leaf (b : Bool)
  | ask (P : Table X → Bool) (l r : Tree X)

def Tree.eval : Tree X → Table X → Bool
  | .leaf b, _ => b
  | .ask P l r, x => if P x then r.eval x else l.eval x

def Tree.Valid (d : ℕ) : ℕ → Tree X → Prop
  | _, .leaf _ => True
  | 0, .ask _ _ _ => False
  | q+1, .ask P l r => Degree d P ∧ Tree.Valid d q l ∧ Tree.Valid d q r

/-- Arbitrary finite mixtures; the random choice is independent of the table. -/
def Decides {n : ℕ} (s d q : ℕ) : Prop :=
  ∃ (R : Type) (_ : Fintype R) (w : R → ℝ) (T : R → Tree (Addr n)),
    (∀ r, 0 ≤ w r) ∧ (∑ r, w r) = 1 ∧ (∀ r, (T r).Valid d q) ∧
    ∀ x, (2:ℝ)/3 ≤ ∑ r, if ((T r).eval x = true ↔ Small s x) then w r else 0

end
end Probes
