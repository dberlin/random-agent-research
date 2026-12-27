module

public import FormulaComposition.TraceChart
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Order.PiLex
public import Mathlib.RingTheory.AdjoinRoot

@[expose] public section

namespace FormulaComposition.Explicit

open Module Polynomial Finset

variable {q : ℕ} {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]

/-- No linear change of basis on the input: the coordinate bits are the
coefficients in the given basis, not in its dual. -/
noncomputable def coefficientEquiv (b : Basis (Fin q) (ZMod 2) F) : F ≃ (Fin q → Bool) :=
  Equiv.ofBijective (fun x i => fieldBit (b.repr x i)) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    constructor
    · intro x y hxy
      apply b.repr.injective
      ext i
      exact fieldBit_injective (congrFun hxy i)
    · rw [Module.card_fintype b]; simp [ZMod.card])

noncomputable def coordinateDual (b : Basis (Fin q) (ZMod 2) F) (i : Fin q) :=
  (traceReadoutEquiv b).symm (fun j => decide (j = i))

theorem coordinateDual_trace (b : Basis (Fin q) (ZMod 2) F) (i j : Fin q) :
    Algebra.trace (ZMod 2) F (b j * coordinateDual b i) = if j = i then 1 else 0 := by
  apply fieldBit_injective
  have he := congrFun ((traceReadoutEquiv b).apply_symm_apply (fun j => decide (j = i))) j
  change fieldBit (Algebra.trace (ZMod 2) F (b j * coordinateDual b i)) = decide (j = i) at he
  rw [he]; split <;> simp_all [fieldBit]

theorem coordinateDual_pair (b : Basis (Fin q) (ZMod 2) F) (i : Fin q) (x : F) :
    Algebra.trace (ZMod 2) F (coordinateDual b i * x) = b.repr x i := by
  rw [mul_comm]
  conv => lhs; rw [← b.sum_repr x]
  simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, coordinateDual_trace]
  simp

noncomputable def coefficientChart (b : Basis (Fin q) (ZMod 2) F) : BinaryChart q F where
  encode := (coefficientEquiv b).symm
  bit := (traceChart b).bit
  zero := (traceChart b).zero
  additive := (traceChart b).additive
  nontrivial := (traceChart b).nontrivial
  dual := coordinateDual b
  recover := by
    intro i x
    change fieldBit (Algebra.trace (ZMod 2) F (coordinateDual b i * (coefficientEquiv b).symm x)) = _
    rw [coordinateDual_pair]
    exact congrFun ((coefficientEquiv b).apply_symm_apply x) i

/-- Words list the non-leading coefficients, with constant coefficient first. -/
noncomputable def monicWord (a : Fin q → Bool) : Polynomial (ZMod 2) :=
  (∑ i, C (if a i then 1 else 0) * X ^ i.val) + X ^ q

def Eligible (a : Fin q → Bool) : Prop :=
  (monicWord a).Monic ∧ (monicWord a).natDegree = q ∧ Irreducible (monicWord a)

theorem exists_eligible (hq : q ≠ 0) : ∃ a : Fin q → Bool, Eligible a := by
  obtain ⟨x, hx⟩ := Field.exists_primitive_element_of_finite_top (ZMod 2) (GaloisField 2 q)
  let f := minpoly (ZMod 2) x
  have hi := IsIntegral.of_finite (ZMod 2) x
  have hm : f.Monic := minpoly.monic hi
  have hd : f.natDegree = q := ((Field.primitive_element_iff_minpoly_natDegree_eq
    (ZMod 2) x).mp hx).trans (GaloisField.finrank 2 hq)
  let a (i : Fin q) := fieldBit (f.coeff i.val)
  have ha (i : Fin q) : (if a i then (1 : ZMod 2) else 0) = f.coeff i.val := by
    have h : ∀ z : ZMod 2, (if fieldBit z then (1 : ZMod 2) else 0) = z := by decide
    exact h _
  have he : monicWord a = f := by
    unfold monicWord
    simp_rw [ha]
    have hs := f.as_sum_range_C_mul_X_pow
    rw [sum_range_succ, show f.coeff f.natDegree = 1 from hm, C_1, one_mul, hd] at hs
    rw [← Fin.sum_univ_eq_sum_range] at hs
    exact hs.symm
  exact ⟨a, by rw [Eligible, he]; exact ⟨hm, hd, minpoly.irreducible hi⟩⟩

noncomputable def candidates (q : ℕ) : Finset (Lex (Fin q → Bool)) := by
  classical
  exact (univ.filter Eligible).image toLex

theorem candidates_nonempty (hq : q ≠ 0) : (candidates q).Nonempty := by
  classical
  obtain ⟨a, ha⟩ := exists_eligible hq
  exact ⟨toLex a, mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩, rfl⟩⟩

noncomputable def first (hq : q ≠ 0) : Fin q → Bool :=
  ofLex ((candidates q).min' (candidates_nonempty hq))

theorem first_spec (hq : q ≠ 0) : Eligible (first hq) ∧
    ∀ a : Fin q → Bool, Eligible a → toLex (first hq) ≤ toLex a := by
  classical
  constructor
  · have hm := min'_mem (candidates q) (candidates_nonempty hq)
    obtain ⟨a, ha, he⟩ := mem_image.mp hm
    unfold first
    rw [← he]
    exact (mem_filter.mp ha).2
  · intro a ha
    exact min'_le _ _ (mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩, rfl⟩)

noncomputable def modulus (hq : q ≠ 0) := monicWord (first hq)

noncomputable def powerBasis (hq : q ≠ 0) : Basis (Fin q) (ZMod 2) (AdjoinRoot (modulus hq)) :=
  (AdjoinRoot.powerBasis' (first_spec hq).1.1).basis.reindex (finCongr (first_spec hq).1.2.1)

end FormulaComposition.Explicit
