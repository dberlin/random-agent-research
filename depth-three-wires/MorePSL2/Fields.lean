import Mathlib
import SmallGroups.Basic

/-!
# Computable fields with 25 and 27 elements

`K25 = 𝔽₅[i]`, `i² = 2`, is Mathlib's `QuadraticAlgebra`.  `K27 = 𝔽₃[t]`, `t³ = t + 2`, is a
structure of three coordinates with the ring operations written out; the ring axioms are
polynomial identities and the inverse is the 25th power, checked by the kernel on the 27 elements
(`K27.isField`); `K27.nonempty_ringEquiv` identifies it with any field with 27 elements.
-/

namespace DepthThree
namespace MorePSL2

/-! ### 25 elements -/

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

instance : Fact (¬ IsSquare (2 : ZMod 5)) := ⟨by decide⟩

/-- The field `𝔽₅[i]`, `i² = 2`, with 25 elements; `⟨a, b⟩` is `a + b i`. -/
abbrev K25 : Type := QuadraticAlgebra (ZMod 5) 2 0

instance : Fintype K25 := Fintype.ofEquiv _ (QuadraticAlgebra.equivProd (2 : ZMod 5) 0).symm

theorem card_K25 : Fintype.card K25 = 25 := by
  rw [Fintype.card_congr (QuadraticAlgebra.equivProd (2 : ZMod 5) 0)]
  simp [ZMod.card]

/-! ### 27 elements -/

/-- The ring `𝔽₃[t] / (t³ - t - 2)`; `⟨a, b, c⟩` is `a + b t + c t²`. -/
@[ext]
structure K27 where
  /-- constant coefficient -/
  a : ZMod 3
  /-- coefficient of `t` -/
  b : ZMod 3
  /-- coefficient of `t²` -/
  c : ZMod 3
deriving DecidableEq

namespace K27

/-- The coordinates. -/
def equivProd : K27 ≃ ZMod 3 × ZMod 3 × ZMod 3 where
  toFun x := (x.a, x.b, x.c)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype K27 := Fintype.ofEquiv _ equivProd.symm

theorem card : Fintype.card K27 = 27 := by
  rw [Fintype.card_congr equivProd]
  simp [ZMod.card]

instance : Zero K27 := ⟨⟨0, 0, 0⟩⟩
instance : One K27 := ⟨⟨1, 0, 0⟩⟩
instance : Add K27 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩⟩
instance : Neg K27 := ⟨fun x => ⟨-x.a, -x.b, -x.c⟩⟩
instance : Mul K27 := ⟨fun x y =>
  ⟨x.a * y.a + 2 * (x.b * y.c + x.c * y.b),
   x.a * y.b + x.b * y.a + (x.b * y.c + x.c * y.b) + 2 * (x.c * y.c),
   x.a * y.c + x.b * y.b + x.c * y.a + x.c * y.c⟩⟩

@[simp] theorem zero_a : (0 : K27).a = 0 := rfl
@[simp] theorem zero_b : (0 : K27).b = 0 := rfl
@[simp] theorem zero_c : (0 : K27).c = 0 := rfl
@[simp] theorem one_a : (1 : K27).a = 1 := rfl
@[simp] theorem one_b : (1 : K27).b = 0 := rfl
@[simp] theorem one_c : (1 : K27).c = 0 := rfl
@[simp] theorem add_a (x y : K27) : (x + y).a = x.a + y.a := rfl
@[simp] theorem add_b (x y : K27) : (x + y).b = x.b + y.b := rfl
@[simp] theorem add_c (x y : K27) : (x + y).c = x.c + y.c := rfl
@[simp] theorem neg_a (x : K27) : (-x).a = -x.a := rfl
@[simp] theorem neg_b (x : K27) : (-x).b = -x.b := rfl
@[simp] theorem neg_c (x : K27) : (-x).c = -x.c := rfl
@[simp] theorem mul_a (x y : K27) :
    (x * y).a = x.a * y.a + 2 * (x.b * y.c + x.c * y.b) := rfl
@[simp] theorem mul_b (x y : K27) :
    (x * y).b = x.a * y.b + x.b * y.a + (x.b * y.c + x.c * y.b) + 2 * (x.c * y.c) := rfl
@[simp] theorem mul_c (x y : K27) :
    (x * y).c = x.a * y.c + x.b * y.b + x.c * y.a + x.c * y.c := rfl

instance : CommRing K27 where
  add_assoc x y z := by ext <;> simp <;> ring
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  add_comm x y := by ext <;> simp <;> ring
  neg_add_cancel x := by ext <;> simp
  mul_assoc x y z := by ext <;> simp <;> ring
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  left_distrib x y z := by ext <;> simp <;> ring
  right_distrib x y z := by ext <;> simp <;> ring
  mul_comm x y := by ext <;> simp <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- The inverse, as the 25th power. -/
def inv25 (x : K27) : K27 :=
  let x2 := x * x
  let x4 := x2 * x2
  let x8 := x4 * x4
  x8 * x8 * x8 * x

theorem mul_inv25 : ∀ x : K27, x ≠ 0 → x * inv25 x = 1 := by decide


theorem isField : IsField K27 :=
  ⟨⟨0, 1, by decide⟩, mul_comm, fun h => ⟨_, mul_inv25 _ h⟩⟩

/-- A field with 27 elements is isomorphic to `K27`. -/
theorem nonempty_ringEquiv (F : Type) [Field F] [Fintype F] (h : Fintype.card F = 27) :
    Nonempty (K27 ≃+* F) := by
  let _ : Field K27 := isField.toField
  exact ⟨FiniteField.ringEquivOfCardEq (by rw [K27.card, h])⟩

end K27

end MorePSL2
end DepthThree
