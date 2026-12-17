module
public import BooleanTransfer
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace BooleanTransfer
open Finset Polynomial Module
abbrev Bit := ZMod 2
abbrev Cube (m : ℕ) := Fin m → Bit
abbrev Side {m : ℕ} (A : Finset (Fin m)) := A → Bit
variable {m D : ℕ} {A : Finset (Fin m)}

theorem bitCases (x : Bit) : x = 0 ∨ x = 1 := by revert x; decide

def sign (x : Bit) : ℚ := if x = 0 then 1 else -1

theorem sign_add (x y : Bit) : sign (x+y) = sign x * sign y := by
  rcases bitCases x with rfl | rfl <;> rcases bitCases y with rfl | rfl <;>
    simp [sign, CharTwo.add_self_eq_zero]

theorem cancel_sum {X : Type} [AddCommGroup X] [Fintype X]
    (f : X → Bit) (d : X) (h : ∀ x, f (x+d) = f x + 1) : (∑ x, sign (f x)) = 0 := by
  have e := Fintype.sum_equiv (Equiv.addRight d) (fun x => -sign (f x))
      (fun x => sign (f x)) (by intro x; simp only [Equiv.coe_addRight, h, sign_add]; simp [sign])
  rw [sum_neg_distrib] at e
  linarith

@[simp] theorem card_side (A : Finset (Fin m)) : Fintype.card (Side A) = 2^A.card := by
  simp [Side, Bit, ZMod.card]

@[simp] theorem card_cube (m : ℕ) : Fintype.card (Cube m) = 2^m := by
  simp [Cube, Bit, ZMod.card]

def ext0 (A : Finset (Fin m)) : Side A →ₗ[Bit] Cube m where
  toFun x i := if h : i ∈ A then x ⟨i,h⟩ else 0
  map_add' x y := by ext i; by_cases h : i ∈ A <;> simp [h]
  map_smul' a x := by ext i; by_cases h : i ∈ A <;> simp [h]

@[simp] theorem ext0_in (x : Side A) (i : A) : ext0 A x i = x i := by simp [ext0]
@[simp] theorem ext0_out (x : Side A) (i : Fin m) (hi : i ∉ A) : ext0 A x i = 0 := by simp [ext0, hi]

theorem ext0_inj (A : Finset (Fin m)) : Function.Injective (ext0 A) := by
  intro x y h; funext i; simpa using congrFun h i.val

theorem ext0_lift {R : Finset (Fin m)} (hr : R ⊆ A) (x : Side R) :
    ∃ z : Side A, ext0 A z = ext0 R x := by
  refine ⟨fun i => ext0 R x i, ?_⟩
  funext i; by_cases hi : i ∈ A
  · simp [ext0, hi]
  · rw [ext0_out _ _ hi, ext0_out _ _ (mt (@hr i) hi)]

variable {E : Type} [Field E] [CharP E 2] [Algebra Bit E]

/-- Field coordinates used for the two seed inputs. `embed` can be any
injective binary encoding, in particular the first `m` basis elements. -/
structure Encoding (m D : ℕ) (E : Type) [Field E] [CharP E 2] [Algebra Bit E] where
  coords : E ≃ₗ[Bit] Cube D
  embed : Cube m →ₗ[Bit] E
  inj : Function.Injective embed

variable (e : Encoding m D E)

def pair (s : Cube D) : E →ₗ[Bit] Bit where
  toFun x := ∑ i, s i * e.coords x i
  map_add' x y := by simp [mul_add, sum_add_distrib]
  map_smul' a x := by simp [mul_sum, mul_left_comm]

theorem pair_sum {x : E} (hx : x ≠ 0) : (∑ s : Cube D, sign (pair e s x)) = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, e.coords x i ≠ 0 := by
    by_contra! h
    exact hx (e.coords.injective (by ext i; simp [h]))
  have hi' := (bitCases _).resolve_left hi
  apply cancel_sum (fun s => pair e s x) (Pi.single i 1)
  intro s
  simp [pair, add_mul, sum_add_distrib, Pi.single_apply, hi']

def lin (x : Cube m) (t : E) := ∑ i, algebraMap Bit E (x i) * t^(2^i.val)

omit [CharP E 2] in
theorem lin_add (x y : Cube m) (t : E) : lin (x+y) t = lin x t + lin y t := by
  simp [lin, add_mul, sum_add_distrib]

abbrev Seed (D : ℕ) := Cube D × Cube D

def evalData (s : Seed D) (x : Cube m) : Bit :=
  pair e s.1 (e.embed x ^ 3 * lin x (e.coords.symm s.2))

def coeff3 (x z y : Cube m) (i : Fin m) : E :=
    cross (e.embed x) (e.embed z) * algebraMap Bit E (y i) +
    cross (e.embed x) (e.embed y) * algebraMap Bit E (z i) +
    cross (e.embed z) (e.embed y) * algebraMap Bit E (x i)

def tri (s : Seed D) (x z y : Cube m) : Bit :=
  pair e s.1 (∑ i, coeff3 e x z y i * (e.coords.symm s.2)^(2^i.val))

theorem tri_eq (s : Seed D) (x z y : Cube m) : tri e s x z y =
    pair e s.1 (cross (e.embed x) (e.embed z) * lin y (e.coords.symm s.2) +
      cross (e.embed x) (e.embed y) * lin z (e.coords.symm s.2) +
      cross (e.embed z) (e.embed y) * lin x (e.coords.symm s.2)) := by
  simp only [tri, lin, coeff3, add_mul, sum_add_distrib, mul_sum, mul_assoc]

omit [Algebra Bit E] in
theorem cross_add (a b c : E) : cross (a+b) c = cross a c + cross b c := by
  unfold cross; rw [add_pow_expChar, add_mul, add_mul]; ring

theorem tri_add (s : Seed D) (x x' z y : Cube m) :
    tri e s (x+x') z y = tri e s x z y + tri e s x' z y := by
  simp only [tri_eq, map_add, lin_add, cross_add, add_mul, mul_add]; abel

theorem tri_symm (s : Seed D) (x z y : Cube m) : tri e s x z y = tri e s z x y := by
  have cs : cross (e.embed x) (e.embed z) = cross (e.embed z) (e.embed x) := by unfold cross; ring
  rw [tri_eq, tri_eq, cs]; congr 1; ring

theorem tri_diff (s : Seed D) (b x z y : Cube m) :
    evalData e s (b+x+z+y) - evalData e s (b+x+z) - evalData e s (b+x+y) -
    evalData e s (b+z+y) + evalData e s (b+x) + evalData e s (b+z) +
    evalData e s (b+y) - evalData e s b = tri e s x z y := by
  have h := congrArg (pair e s.1) (third_difference (e.embed b) (lin b (e.coords.symm s.2))
    (e.embed x) (e.embed z) (e.embed y) (lin x (e.coords.symm s.2)) (lin z (e.coords.symm s.2))
    (lin y (e.coords.symm s.2)))
  simp only [tri_eq, evalData, map_add, map_sub, lin_add] at h ⊢
  exact h

#print axioms tri_diff
end BooleanTransfer
