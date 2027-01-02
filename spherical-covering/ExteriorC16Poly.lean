module

public import Mathlib.Basic.Real.Basic

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16

/-- Rational polynomials in the three coordinates of the (C16) boxes. -/
inductive Poly where
  | lit : ℚ → Poly
  | r | t | T
  | add : Poly → Poly → Poly
  | mul : Poly → Poly → Poly
  | neg : Poly → Poly
  | pow : Poly → ℕ → Poly

namespace Poly

instance : Add Poly := ⟨add⟩
instance : Mul Poly := ⟨mul⟩
instance : Neg Poly := ⟨neg⟩
instance : Sub Poly := ⟨fun p q => add p (neg q)⟩
instance : Pow Poly ℕ := ⟨pow⟩
instance (n : ℕ) : OfNat Poly n := ⟨lit n⟩

noncomputable def eval (r t T : ℝ) : Poly → ℝ
  | .lit a => a
  | .r => r
  | .t => t
  | .T => T
  | .add p q => eval r t T p + eval r t T q
  | .mul p q => eval r t T p * eval r t T q
  | .neg p => -eval r t T p
  | .pow p k => eval r t T p ^ k

variable (r t T : ℝ) (p q : Poly)

@[simp] lemma eval_lit (a : ℚ) : eval r t T (.lit a) = a := by rw [eval]
@[simp] lemma eval_r : eval r t T .r = r := by rw [eval]
@[simp] lemma eval_t : eval r t T .t = t := by rw [eval]
@[simp] lemma eval_T : eval r t T .T = T := by rw [eval]
@[simp] lemma eval_add : eval r t T (p+q) = eval r t T p + eval r t T q := by
  change eval r t T (.add p q) = _
  rw [eval]
@[simp] lemma eval_mul : eval r t T (p*q) = eval r t T p * eval r t T q := by
  change eval r t T (.mul p q) = _
  rw [eval]
@[simp] lemma eval_neg : eval r t T (-p) = -eval r t T p := by
  change eval r t T (.neg p) = _
  rw [eval]
@[simp] lemma eval_sub : eval r t T (p-q) = eval r t T p - eval r t T q := by
  change eval r t T (p + -q) = _
  rw [eval_add,eval_neg,sub_eq_add_neg]
@[simp] lemma eval_pow (k : ℕ) : eval r t T (p^k) = eval r t T p ^ k := by
  change eval r t T (.pow p k) = _
  rw [eval]

end Poly
end SphericalCovering.AngularLoss.Exterior.C16
