module

public import PachSphericalContinuity

@[expose] public section
noncomputable section
namespace PachSelection.Spherical.Cluster
open Finset
variable {m : ℕ}

/-- Two extremal rows interpolate from coincidence to opposition.
The middle block uses the remaining `m` orthogonal coordinates. -/
def rows (m : ℕ) (d t : ℝ) : Fin (m+2) → Fin (m+2) → ℝ :=
  Fin.cons (Fin.cons t (Fin.cons (1-t) 0))
    (Fin.cons (Fin.cons (-t) (Fin.cons (1-t) 0))
      (fun i : Fin m => Fin.cons 0 (Fin.cons 1 (Pi.single i d))))

lemma nonzero (m : ℕ) (d t : ℝ) (i : Fin (m+2)) : rows m d t i ≠ 0 := by
  intro h
  have h₀ := congrFun h 0
  have h₁ := congrFun h (Fin.succ 0)
  cases i using Fin.cases with
  | zero => simp [rows] at h₀ h₁; linarith
  | succ i =>
    cases i using Fin.cases with
    | zero => simp [rows] at h₀ h₁; linarith
    | succ j => simp [rows] at h₁

lemma continuous_rows (m : ℕ) : Continuous (fun p : ℝ × ℝ => rows m p.1 p.2) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => simpa [rows] using (continuous_snd : Continuous (fun p : ℝ × ℝ => p.2))
    | succ j => cases j using Fin.cases <;> simp only [rows,Fin.cons_zero,Fin.cons_succ] <;> fun_prop
  | succ i =>
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simp only [rows,Fin.cons_succ,Fin.cons_zero]; fun_prop
      | succ j => cases j using Fin.cases <;> simp only [rows,Fin.cons_zero,Fin.cons_succ] <;> fun_prop
    | succ i =>
      cases j using Fin.cases with
      | zero => exact continuous_const
      | succ j =>
        cases j using Fin.cases with
        | zero => exact continuous_const
        | succ j =>
          simp only [rows,Fin.cons_succ,Pi.single_apply]
          split <;> fun_prop

lemma continuous_volume (m : ℕ) : Continuous (fun p : ℝ × ℝ => chance univ (rows m p.1 p.2)) := by
  rw [continuous_iff_continuousAt]
  intro p
  let f (x : ℝ × ℝ) := rows m x.1 x.2
  have hc : ContinuousAt (chance univ) (f p) := chance_continuous univ (nonzero m p.1 p.2)
  exact hc.comp (show ContinuousAt f p from (continuous_rows m).continuousAt)

theorem independent (m : ℕ) {d t : ℝ} (hd : 0 < d) (ht : 0 < t) (ht' : t < 1) :
    LinearIndependent ℝ (rows m d t) := by
  rw [Fintype.linearIndependent_iff]
  intro a h
  have he (j : Fin (m+2)) := congrFun h j
  have hz (i : Fin m) : a i.succ.succ = 0 := by
    have hi := he i.succ.succ
    simp [Finset.sum_apply,Fin.sum_univ_succ,rows,Pi.single_apply,mul_ite] at hi
    exact hi.resolve_right hd.ne'
  have h₀ := he 0
  have h₁ := he (Fin.succ 0)
  simp [Finset.sum_apply,Fin.sum_univ_succ,rows,hz] at h₀ h₁
  have hsub : a 0 - a (Fin.succ 0) = 0 := by
    have z : (a 0 - a (Fin.succ 0))*t = 0 := by
      rw [sub_mul,sub_eq_add_neg]
      exact h₀
    exact (mul_eq_zero.mp z).resolve_right ht.ne'
  have hadd : a 0 + a (Fin.succ 0) = 0 := by
    have z : (a 0+a (Fin.succ 0))*(1-t) = 0 := by
      rw [add_mul]
      exact h₁
    exact (mul_eq_zero.mp z).resolve_right (sub_pos.mpr ht').ne'
  intro i
  cases i using Fin.cases with
  | zero => linarith only [hsub,hadd]
  | succ i =>
    cases i using Fin.cases with
    | zero => linarith only [hsub,hadd]
    | succ i => exact hz i

lemma middle_eval (d t : ℝ) (x : Fin (m+2) → ℝ) (i : Fin m) :
    rows m d t i.succ.succ ⬝ᵥ x = x (Fin.succ 0)+d*x i.succ.succ := by
  simp [dotProduct,rows,Fin.sum_univ_succ,Pi.single_apply,ite_mul]

lemma first_eval (d t : ℝ) (x : Fin (m+2) → ℝ) :
    rows m d t 0 ⬝ᵥ x = t*x 0+(1-t)*x (Fin.succ 0) := by
  simp [dotProduct,rows,Fin.sum_univ_succ]

lemma second_eval (d t : ℝ) (x : Fin (m+2) → ℝ) :
    rows m d t (Fin.succ 0) ⬝ᵥ x = -t*x 0+(1-t)*x (Fin.succ 0) := by
  simp [dotProduct,rows,Fin.sum_univ_succ]

end PachSelection.Spherical.Cluster
