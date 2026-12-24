module

public import Model
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Matrix.DotProduct

@[expose] public section
noncomputable section
namespace SliceCore
open Classical

variable {I V R : Type} [Fintype V] [CommRing R]

/-- Linear equations in individual slots. A list may contain repeated or zero equations. -/
def Meets {J : Type} (slot : J → I) (f : J → V → R) (h : I → V → R) : Prop :=
  ∀ j, f j ⬝ᵥ h (slot j) = 0

variable [Fintype I]

def test (T : (I → V) → R) (h : I → V → R) : R :=
  ∑ x, T x * ∏ i, h i (x i)

/-- Contract only the slots other than `s`. The `s`-component of `h` is ignored. -/
def output (T : (I → V) → R) (s : I) (h : I → V → R) (v : V) : R :=
  ∑ x, if x s = v then T x * ∏ i ∈ Finset.univ.erase s, h i (x i) else 0

def probe {J : Type} (A : J → I → V → R) [Fintype J] (t : J → R) (i : I) (v : V) : R :=
  ∑ j, t j * A j i v

variable {F : Type} [Field F] {k : ℕ}

def Vanishes (T : (I → V) → F) (slot : Fin k → I) (f : Fin k → V → F) : Prop :=
  ∀ h, Meets slot f h → test T h = 0

/-- A change in the slot order is immaterial, but individual budgets are not. -/
def Feasible (T : (I → V) → F) (slot : Fin k → I) : Prop :=
  ∃ D : Decomp T k, D.slot = slot

theorem output_dot (T : (I → V) → R) (s : I) (h : I → V → R) :
    output T s h ⬝ᵥ h s = test T h := by
  simp only [dotProduct, output, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  unfold test
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), mul_assoc,
    Finset.prod_erase_mul _ _ (Finset.mem_univ s)]

end SliceCore
