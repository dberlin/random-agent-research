module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Dual.Defs

@[expose] public section
noncomputable section
namespace SliceCore.Block
open Polynomial Module

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

/-- Polynomial on the planes used to test a quadratic parametrization. The
outer variable is the distance from the base point, the inner one the tilt. -/
def PlaneTest (P : V → F) : Prop :=
  ∀ a v w : V, ∃ q : Polynomial (Polynomial F), ∀ s t : F,
    (q.map (evalRingHom s)).eval t = P (a + t • (v + s • w))

private theorem diagonal_eval (q : Polynomial (Polynomial F)) (t : F) :
    (q.eval X).eval t = (q.map (evalRingHom t)).eval t := by
  have h := eval_map_apply (p := q) (evalRingHom t) X
  simpa using h.symm

/-- Surjectivity of the linear part suffices in arbitrary characteristic.
If the test vanishes along every available parabola, its first potentially
nonzero coefficient vanishes along every line. -/
theorem tangent_test [Infinite F] {P : V → F} (poly : PlaneTest P) (a : V)
    (curves : ∀ v : V, ∃ w : V, ∀ t : F, P (a + t • (v + t • w)) = 0) :
    ∀ x, P x = 0 := by
  have van (k : ℕ) : ∀ (v : V) (p : Polynomial F),
      (∀ t : F, p.eval t = P (a + t • v)) → p.coeff k = 0 := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro v p hp
      obtain ⟨w, hw⟩ := curves v
      obtain ⟨q, hq⟩ := poly a v w
      have line : p = q.map (evalRingHom 0) := by
        apply Polynomial.funext
        intro t
        rw [hp, hq]; simp
      have div : X ^ k ∣ q := by
        apply X_pow_dvd_iff.mpr
        intro d hd
        apply Polynomial.funext
        intro s
        have e := ih d hd _ _ (hq s)
        rw [coeff_map] at e
        simpa using e
      have diag : q.eval X = 0 := by
        apply Polynomial.funext
        intro t
        rw [diagonal_eval, hq, hw, eval_zero]
      obtain ⟨r, hr⟩ := div
      rw [hr, eval_mul, eval_pow, eval_X] at diag
      have zero := (mul_eq_zero.mp diag).resolve_left (pow_ne_zero _ X_ne_zero)
      have c := diagonal_eval r 0
      rw [zero, eval_zero, ← coeff_zero_eq_eval_zero] at c
      rw [line, hr, Polynomial.map_mul, Polynomial.map_pow, map_X, coeff_X_pow_mul']
      simpa using c.symm
  intro x
  obtain ⟨q, hq⟩ := poly a (x-a) 0
  let p := q.map (evalRingHom 0)
  have line (t : F) : p.eval t = P (a + t • (x-a)) := by
    unfold p; rw [hq]; simp
  have zero : p = 0 := by
    ext k
    rw [van k _ _ line, coeff_zero]
  simpa [zero] using (line 1).symm

/-- A determinant of evaluations is a polynomial test, also for empty minors. -/
theorem plane_det {I : Type} [Fintype I] [DecidableEq I] (M : I → I → V) :
    PlaneTest (fun f : Dual F V => (Matrix.of fun i j => f (M i j)).det) := by
  intro a v w
  let Q : Matrix I I (Polynomial (Polynomial F)) := Matrix.of fun i j =>
    C (C (a (M i j))) + X * C (C (v (M i j)) + X * C (w (M i j)))
  refine ⟨Q.det, fun s t => ?_⟩
  change (evalRingHom t) ((mapRingHom (evalRingHom s)) Q.det) = _
  rw [RingHom.map_det, RingHom.map_det]
  congr 1
  ext i j
  simp [Q, smul_eq_mul]
  rw [mul_add, mul_comm (w (M i j)) s]

#check tangent_test
#print axioms tangent_test
#check plane_det
#print axioms plane_det
end SliceCore.Block
