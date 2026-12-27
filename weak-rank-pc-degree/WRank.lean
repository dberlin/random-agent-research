module

public import Mathlib

@[expose] public section

/-! The weak rank principle over a field. Variables of the two matrices
are disjoint, including on the diagonal. No Boolean field equations are used. -/

namespace WeakRank
open MvPolynomial
noncomputable section

abbrev Var (m r : ℕ) := (Fin m × Fin r) ⊕ (Fin r × Fin m)
abbrev Ix (m : ℕ) := Fin m × Fin m
abbrev Poly (K : Type*) [CommSemiring K] (m r : ℕ) := MvPolynomial (Var m r) K

variable {m r : ℕ}

def x (K : Type*) [Field K] (i : Fin m) (k : Fin r) : Poly K m r := X (.inl (i,k))
def y (K : Type*) [Field K] (k : Fin r) (j : Fin m) : Poly K m r := X (.inr (k,j))

def gram (K : Type*) [Field K] (r : ℕ) (i j : Fin m) : Poly K m r :=
  ∑ k : Fin r, x K i k * y K k j

variable {K : Type*} [Field K]

def eqn (A : Matrix (Fin m) (Fin m) K) (r : ℕ) (i j : Fin m) : Poly K m r :=
  gram K r i j - C (A i j)

/-- Finite polynomial-calculus derivation trees. A shared line may be
reused by repeating its subtree; this measures degree, not proof length. -/
inductive PC (A : Matrix (Fin m) (Fin m) K) (r D : ℕ) : Poly K m r → Prop where
  | ax (i j : Fin m) (h : (eqn A r i j).totalDegree ≤ D) : PC A r D (eqn A r i j)
  | zero : PC A r D 0
  | add {p q} : PC A r D p → PC A r D q → PC A r D (p + q)
  | smul (c : K) {p} : PC A r D p → PC A r D (c • p)
  | mulX (v : Var m r) {p} : PC A r D p → p.totalDegree < D → PC A r D (X v * p)

/-- Static certificates charge each product individually, before cancellation. -/
def NS (A : Matrix (Fin m) (Fin m) K) (r D : ℕ) (p : Poly K m r) : Prop :=
  ∃ q : Ix m → Poly K m r, (∀ a, (q a * eqn A r a.1 a.2).totalDegree ≤ D) ∧
    p = ∑ a : Ix m, q a * eqn A r a.1 a.2

/-- Homogeneous Koszul certificate. In characteristic two the zero diagonal
is a separate requirement. In degrees zero and one the coefficients vanish. -/
def Koszul (r d : ℕ) (q : Ix m → Poly K m r) : Prop :=
  ∃ c : Ix m → Ix m → Poly K m r, (∀ a b, (c a b).IsHomogeneous (d - 2)) ∧
    (∀ a b, d < 2 → c a b = 0) ∧ (∀ a b, c a b = -c b a) ∧ (∀ a, c a a = 0) ∧
    ∀ a, q a = ∑ b : Ix m, c a b * gram K r b.1 b.2

end
end WeakRank
