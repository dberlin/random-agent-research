module

public import PachIteration

@[expose] public section

namespace PachSelection

open MvPolynomial

theorem complex_slice_eval {d : ℕ} {p : GroupedPolynomial (d+1)} {x y : Fin d → ℝ}
    {A B : Polynomial ℝ}
    (he : ∀ u v : ℝ, groupedEval p (Fin.cons u x) (Fin.cons v y) =
      A.eval v + u * B.eval v) (u v : ℂ) :
    MvPolynomial.eval₂Hom (algebraMap ℝ ℂ)
      (Sum.elim (Fin.cons u (fun i => (x i : ℂ))) (Fin.cons v (fun i => (y i : ℂ)))) p =
      Polynomial.aeval v A + u * Polynomial.aeval v B := by
  let S : GroupedPolynomial (d+1) →+* MvPolynomial Bool ℝ := eval₂Hom C
    (Sum.elim (Fin.cons (X false) (fun i => C (x i))) (Fin.cons (X true) (fun i => C (y i))))
  let T : Polynomial ℝ →+* MvPolynomial Bool ℝ := Polynomial.eval₂RingHom C (X true)
  have hid : S p = T A + X false * T B := by
    apply MvPolynomial.funext
    intro z
    have hs : (eval z).comp S = eval (Sum.elim (Fin.cons (z false) x) (Fin.cons (z true) y)) := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [S]
      · rintro (i | i) <;> cases i using Fin.cases <;> simp [S]
    have ht : (eval z).comp T = Polynomial.evalRingHom (z true) := by
      apply Polynomial.ringHom_ext <;> simp [T]
    rw [map_add, map_mul, eval_X, ← RingHom.comp_apply, hs,
      ← RingHom.comp_apply, ht, ← RingHom.comp_apply, ht]
    exact he (z false) (z true)
  let E := eval₂Hom (algebraMap ℝ ℂ) (fun b : Bool => if b then v else u)
  have hs : E.comp S = eval₂Hom (algebraMap ℝ ℂ)
      (Sum.elim (Fin.cons u (fun i => (x i : ℂ))) (Fin.cons v (fun i => (y i : ℂ)))) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [S, E]
    · rintro (i | i) <;> cases i using Fin.cases <;> simp [S, E]
  have ht : E.comp T = (Polynomial.aeval v : Polynomial ℝ →ₐ[ℝ] ℂ).toRingHom := by
    apply Polynomial.ringHom_ext <;> simp [T, E]
  rw [← hs, RingHom.comp_apply, hid, map_add, map_mul,
    ← RingHom.comp_apply, ht, ← RingHom.comp_apply E T, ht]
  simp [E]

end PachSelection
