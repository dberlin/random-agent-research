module

public import FormulaComposition.PowerChart
public import FormulaComposition.ExplicitLift
public import FormulaComposition.ExplicitEstimates
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace FormulaComposition.Explicit

open Real Finset

noncomputable def layout (n : ℕ) :
    Fin n ≃ Slots (width n) (keyLength n) (blockLength n) (padding n) :=
  ((finCongr (dimensions n).symm).trans finSumFinEquiv.symm).trans
    (Equiv.sumCongr finProdFinEquiv.symm (finSumFinEquiv.symm.trans
      (Equiv.sumCongr finProdFinEquiv.symm (Equiv.refl _))))

section

variable {q : ℕ} (hq : q ≠ 0)

instance modulus_irreducible : Fact (Irreducible (modulus hq)) := ⟨(first_spec hq).1.2.2⟩

noncomputable instance fieldEnumeration : Fintype (AdjoinRoot (modulus hq)) :=
  Fintype.ofEquiv (Fin q → ZMod 2) (powerBasis hq).equivFun.symm.toEquiv

noncomputable def chart := coefficientChart (powerBasis hq)

end

/-- The manuscript's single family, including a convention for n = 0,1. -/
noncomputable def family (n : ℕ) : (Fin n → Bool) → Bool :=
  if h : width n ≠ 0 then (chart h).explicit (layout n) else fun _ => false

/-- A field-operation program. Each step performs a multiply-add at the
fixed point `z`; a single final multiply by y gives the odd polynomial. -/
inductive Horner (F : Type) where
  | zero
  | step (a : F) (rest : Horner F)

namespace Horner

variable {F : Type} [Field F]

def run (z : F) : Horner F → F
  | .zero => 0
  | .step a rest => a + z * rest.run z

def operations : Horner F → ℕ
  | .zero => 0
  | .step _ rest => 2 + rest.operations

def build : (t : ℕ) → (Fin t → F) → Horner F
  | 0, _ => .zero
  | t + 1, a => .step (a 0) (build t (fun j => a j.succ))

omit [Field F] in
theorem build_cost (t : ℕ) (a : Fin t → F) : (build t a).operations = 2 * t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [build, operations, ih]; omega

theorem correct (t : ℕ) (a : Fin t → F) (y : F) : y * (build t a).run (y ^ 2) = oddEval a y := by
  induction t with
  | zero => simp [build, run, oddEval]
  | succ t ih =>
    rw [build, run, mul_add, mul_left_comm y (y ^ 2), ih, oddEval, oddEval, Fin.sum_univ_succ,
      Fin.val_zero, mul_zero, zero_add, pow_one, mul_comm (a 0), mul_sum]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [Fin.val_succ, show 2 * (j.val + 1) + 1 = 2 + (2 * j.val + 1) by omega, pow_add]
    ring

end Horner

/-- Number of candidate irreducibility tests for an exhaustive lexicographic
minimum. Each test and each field operation has cost polynomial in q. -/
theorem candidate_cost (n : ℕ) (hn : 1 ≤ n) :
    Fintype.card (Fin (width n) → Bool) ≤ 32 * n ^ 5 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h₂ := log_pos (by norm_num : (1 : ℝ) < 2)
  have hp : 0 ≤ logb 2 n := div_nonneg (log_nonneg hn') h₂.le
  have hc := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one hp) h₂
  have hlog : logb 2 n * log 2 = log n := div_mul_cancel₀ _ h₂.ne'
  have hb : (2 : ℝ) ^ width n ≤ 32 * (n : ℝ) ^ 5 := by
    rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_mul (by norm_num)
      (by positivity), show (32 : ℝ) = 2 ^ 5 by norm_num, log_pow, log_pow, width]
    push_cast
    linarith
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  exact_mod_cast hb

/-- A uniform evaluation certificate in the field-operation model. The input
index arithmetic is the fixed row-major `layout`. Candidate tests, input-bit
loads, parity updates, square, multiply-add steps, final multiply and trace are
charged separately. The bound is polynomial and the program uses no advice. -/
theorem polynomial_evaluation (n : ℕ) (hn : 1 ≤ n) (hq : width n ≠ 0) (x : Fin n → Bool) :
    let e := chart hq
    let a := e.unpackKey (layout n) x
    let y := e.encode (parities (BinaryChart.unpackData (layout n) x))
    let prog := Horner.build (keyLength n) a
    family n x = fieldBit (Algebra.trace (ZMod 2) _ (y * prog.run (y ^ 2))) ∧
      Fintype.card (Fin (width n) → Bool) + n + width n * blockLength n +
        prog.operations + 3 ≤ 32 * n ^ 5 + 4 * n + 3 := by
  dsimp only
  constructor
  · rw [Horner.correct, family, dite_eq_left hq]
    rfl
  · rw [Horner.build_cost]
    have ht : keyLength n * (2 * width n) ≤ n := Nat.div_mul_le_self _ _
    rw [show keyLength n * (2 * width n) = 2 * (keyLength n * width n) by ring] at ht
    have hu := Nat.mul_le_mul_left (keyLength n) (show 1 ≤ width n by omega)
    have hd := dimensions n
    have hc := candidate_cost n hn
    omega

end FormulaComposition.Explicit
