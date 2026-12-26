module

public import PachIteration

@[expose] public section

namespace PachSelection

open MvPolynomial

variable {d : ℕ}

/-- Affinity in each left variable separately, with all right variables fixed. -/
def LeftAffine (p : GroupedPolynomial d) : Prop :=
  ∀ (i : Fin d) (x y : Fin d → ℝ) (t : ℝ),
    groupedEval p (Function.update x i t) y = groupedEval p (Function.update x i 0) y +
      t * (groupedEval p (Function.update x i 1) y - groupedEval p (Function.update x i 0) y)

variable {p : GroupedPolynomial (d + 1)}

/-- Interpolate before extracting the linear coefficient in the first pair. -/
theorem LeftAffine.step (h : LeftAffine p) : LeftAffine (groupedStep p) := by
  intro i x y t
  let F (r : ℝ) := (groupedHead p).map (eval (Sum.elim (Function.update x i r) y))
  have hu (s r : ℝ) : Function.update (Fin.cons s x : Fin (d + 1) → ℝ) i.succ r =
      Fin.cons s (Function.update x i r) := by
    funext j
    cases j using Fin.cases with
    | zero => rw [Function.update_of_ne (Fin.succ_ne_zero i).symm, Fin.cons_zero, Fin.cons_zero]
    | succ j => by_cases hj : j = i <;> simp [hj]
  have heq : F t = F 0 + Polynomial.C t * (F 1 - F 0) := by
    apply Polynomial.funext
    intro s
    simp only [F, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, groupedHead_eval]
    simpa only [hu] using h i.succ (Fin.cons s x) (Fin.cons s y) t
  simpa only [F, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
    Polynomial.coeff_map, groupedEval, groupedStep] using
    congrArg (fun f : Polynomial ℝ => f.coeff 1) heq

private theorem groupedRightSlice (p : GroupedPolynomial (d + 1))
    (x : Fin (d + 1) → ℝ) (y : Fin d → ℝ) :
    ∃ A : Polynomial ℝ, ∀ v : ℝ, groupedEval p x (Fin.cons v y) = A.eval v := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨Polynomial.C a, by simp [groupedEval]⟩
  | add p q hp hq =>
    obtain ⟨A, hA⟩ := hp
    obtain ⟨B, hB⟩ := hq
    refine ⟨A + B, fun v => ?_⟩
    rw [Polynomial.eval_add, ← hA, ← hB, groupedEval, map_add, groupedEval, groupedEval]
  | mul_X p i hp =>
    obtain ⟨A, hA⟩ := hp
    obtain ⟨B, hB⟩ : ∃ B : Polynomial ℝ, ∀ v : ℝ,
        Sum.elim x (Fin.cons v y) i = B.eval v := by
      rcases i with i | i
      · exact ⟨Polynomial.C (x i), by simp⟩
      cases i using Fin.cases with
      | zero => exact ⟨Polynomial.X, by simp⟩
      | succ i => exact ⟨Polynomial.C (y i), by simp⟩
    refine ⟨A * B, fun v => ?_⟩
    rw [Polynomial.eval_mul, ← hA, ← hB, groupedEval, map_mul, eval_X, groupedEval]

/-- The first left variable interpolates between two polynomial right slices. -/
theorem LeftAffine.slice (h : LeftAffine p) (x y : Fin d → ℝ) :
    ∃ A B : Polynomial ℝ, ∀ u v : ℝ, groupedEval p (Fin.cons u x) (Fin.cons v y) =
      A.eval v + u * B.eval v := by
  obtain ⟨A, hA⟩ := groupedRightSlice p (Fin.cons 0 x) y
  obtain ⟨D, hD⟩ := groupedRightSlice p (Fin.cons 1 x) y
  refine ⟨A, D - A, fun u v => ?_⟩
  have hu (t : ℝ) : Function.update (Fin.cons 0 x : Fin (d + 1) → ℝ) 0 t = Fin.cons t x := by
    funext i
    cases i using Fin.cases <;> simp
  simpa only [hu, hA, hD, Polynomial.eval_sub] using h 0 (Fin.cons 0 x) (Fin.cons v y) u

end PachSelection
