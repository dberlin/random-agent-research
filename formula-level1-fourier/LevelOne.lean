module

public import Mathlib

/-! Sign cubes, first Fourier coefficients and De Morgan leaf counts. -/

@[expose] public section
namespace LevelOne
open Finset
noncomputable section

abbrev Cube (n : ℕ) := Fin n → Bool

def sign (b : Bool) : ℝ := if b then 1 else -1

variable {n : ℕ}

def coeff (f : Cube n → Bool) (i : Fin n) : ℝ :=
  univ.expect fun x => sign (f x) * sign (x i)

def level (f : Cube n → Bool) : ℝ := ∑ i, |coeff f i|

def phi (s : ℝ) : ℝ := Real.sqrt (s / Real.log (Real.log (s + 16)))

inductive Formula (n : ℕ) where
  | lit (i : Fin n) (positive : Bool)
  | conj (left right : Formula n)
  | disj (left right : Formula n)

namespace Formula

def eval : Formula n → Cube n → Bool
  | .lit i p, x => x i == p
  | .conj a b, x => eval a x && eval b x
  | .disj a b, x => eval a x || eval b x

def leaves : Formula n → ℕ
  | .lit _ _ => 1
  | .conj a b | .disj a b => leaves a + leaves b

def reads (i : Fin n) : Formula n → ℕ
  | .lit j _ => if i = j then 1 else 0
  | .conj a b | .disj a b => reads i a + reads i b

end Formula

def LevelBound (C : ℝ) : Prop :=
  ∀ {n : ℕ} (f : Formula n), level f.eval ≤ C * phi f.leaves

end
end LevelOne
