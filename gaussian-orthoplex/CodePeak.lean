module

public import PressureGaussian

@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

namespace GaussianOrthoplex
noncomputable section

variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin (2 * d)

def codePeak (u : I → E) (x : E) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => ⟪u i, x⟫)

def codeMoment (u : I → E) (a : ℝ) : ℝ :=
  ∫ x, Real.exp (a * codePeak u x) ∂stdGaussian E

theorem codePeak_le_iff (u : I → E) (x : E) (t : ℝ) :
    codePeak u x ≤ t ↔ ∀ i, ⟪u i, x⟫ ≤ t := by
  simp only [codePeak, Finset.sup'_le_iff, Finset.mem_univ, forall_const]

theorem le_codePeak (u : I → E) (x : E) (i : I) : ⟪u i, x⟫ ≤ codePeak u x :=
  (codePeak_le_iff u x _).mp le_rfl i

theorem codePeak_attained (u : I → E) (x : E) : ∃ i, ⟪u i, x⟫ = codePeak u x := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ) Finset.univ_nonempty
    (fun i => ⟪u i, x⟫)
  exact ⟨i, hi.symm⟩

theorem codePeak_continuous (u : I → E) : Continuous (codePeak u) := by
  unfold codePeak
  exact Continuous.finset_sup'_apply (f := fun i x => ⟪u i, x⟫) Finset.univ_nonempty
    fun _ _ => continuous_const.inner continuous_id

omit [NeZero d] in
theorem projection_exp_integrable {v : E} (hv : ‖v‖ = 1) (a : ℝ) :
    Integrable (fun x => Real.exp (a * ⟪v, x⟫)) (stdGaussian E) := by
  have h : Integrable (fun s => Real.exp (a * s)) ((stdGaussian E).map (innerSL ℝ v)) := by
    rw [standard_unit_projection v hv]
    exact integrable_exp_mul_gaussianReal a
  exact h.comp_measurable (innerSL ℝ v).continuous.measurable

theorem codeExp_integrable {u : I → E} (hu : ∀ i, ‖u i‖ = 1) (a : ℝ) :
    Integrable (fun x => Real.exp (a * codePeak u x)) (stdGaussian E) := by
  have hi : Integrable (fun x => ∑ i, Real.exp (a * ⟪u i, x⟫)) (stdGaussian E) :=
    integrable_finsetSum _ fun i _ => projection_exp_integrable (hu i) a
  have hc := codePeak_continuous u
  refine hi.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  obtain ⟨i, hi'⟩ := codePeak_attained u x
  rw [← hi']
  exact Finset.single_le_sum (f := fun j => Real.exp (a * ⟪u j, x⟫))
    (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ i)

end
end GaussianOrthoplex
