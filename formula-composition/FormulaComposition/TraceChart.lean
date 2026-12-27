module

public import FormulaComposition.DualBCH
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

@[expose] public section

namespace FormulaComposition

open Module

variable {q : ℕ} {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]

/-- Interpret a prime-field coordinate as a bit. -/
def fieldBit (a : ZMod 2) : Bool := decide (a ≠ 0)

theorem fieldBit_injective : Function.Injective fieldBit := by
  intro a b
  have h : ∀ x y : ZMod 2, fieldBit x = fieldBit y → x = y := by decide
  exact h a b

theorem fieldBit_add (a b : ZMod 2) :
    boolSign (fieldBit (a + b)) = boolSign (fieldBit a) * boolSign (fieldBit b) := by
  have h : ∀ a b : ZMod 2, fieldBit (a + b) = xor (fieldBit a) (fieldBit b) := by decide
  rw [h]
  cases fieldBit a <;> cases fieldBit b <;> norm_num [boolSign]

/-- Coordinate readout in the basis dual to `b` under the trace pairing. -/
noncomputable def readout (b : Basis (Fin q) (ZMod 2) F) (x : F) (i : Fin q) : Bool :=
  fieldBit (Algebra.trace (ZMod 2) F (b i * x))

theorem readout_injective (b : Basis (Fin q) (ZMod 2) F) : Function.Injective (readout b) := by
  intro x y h
  let T := Algebra.trace (ZMod 2) F
  have hzero (i : Fin q) : T (b i * (x - y)) = 0 := by
    rw [mul_sub, map_sub]
    exact sub_eq_zero.mpr (fieldBit_injective (congrFun h i))
  apply sub_eq_zero.mp
  apply (traceForm_nondegenerate (ZMod 2) F).1
  intro z
  rw [Algebra.traceForm_apply, mul_comm]
  change T (z * (x - y)) = 0
  rw [← b.sum_repr z]
  simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, hzero, smul_zero,
    Finset.sum_const_zero]

noncomputable def traceReadoutEquiv (b : Basis (Fin q) (ZMod 2) F) : F ≃ (Fin q → Bool) :=
  Equiv.ofBijective (readout b) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨readout_injective b, by rw [Module.card_fintype b]; simp [ZMod.card]⟩)

/-- A genuine instance of the field presentation, for any trace-dual basis.
In particular the abstract chart in `pinned_list` is not a hardness premise. -/
noncomputable def traceChart (b : Basis (Fin q) (ZMod 2) F) : BinaryChart q F where
  encode := (traceReadoutEquiv b).symm
  bit x := fieldBit (Algebra.trace (ZMod 2) F x)
  zero := by simp [fieldBit]
  additive := by intro x y; rw [map_add, fieldBit_add]
  nontrivial := by
    by_contra! h
    have hz : (1 : F) = 0 := by
      apply (traceForm_nondegenerate (ZMod 2) F).1
      intro x
      rw [Algebra.traceForm_apply, one_mul]
      simpa [fieldBit] using h x
    exact one_ne_zero hz
  dual := b
  recover := by
    intro i x
    exact congrFun ((traceReadoutEquiv b).apply_symm_apply x) i

end FormulaComposition
