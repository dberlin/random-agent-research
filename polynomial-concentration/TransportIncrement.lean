module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace TransportIncrement
open Set

variable {C h : ℝ}

/-- Integrate the logarithmic derivative on the single rate interval. The
mean value theorem suffices since the interval has bounded aspect ratio. -/
theorem integrate (hc : 0 ≤ C) (hh : 0 < h) (f : ℝ → ℝ)
    (hf : ∀ t ∈ Icc ((1-1/4)*h) h, DifferentiableAt ℝ f t ∧
      -(C * Real.sqrt t) ≤ t * deriv f t) :
    f ((1-1/4)*h) ≤ f h + C * Real.sqrt h / 2 := by
  let a := (1-1/4)*h
  have ha : a < h := by unfold a; linarith
  have hd : DifferentiableOn ℝ f (Icc a h) := fun t ht => (hf t ht).1.differentiableWithinAt
  obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope f ha hd.continuousOn (hd.mono Ioo_subset_Icc_self)
  have ht' : 0 < t := by linarith [ht.1, show a = (1-1/4)*h by rfl]
  have hstep : h-a ≤ t/2 := by linarith [ht.1, show a = (1-1/4)*h by rfl]
  have hlow := (hf t (Ioo_subset_Icc_self ht)).2
  rw [he, ← mul_div_assoc, le_div_iff₀ (sub_pos.mpr ha)] at hlow
  have hp : C * Real.sqrt t ≤ C * Real.sqrt h := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht.2.le) hc
  apply le_of_mul_le_mul_left _ ht'
  change t * f a ≤ _
  linarith only [hlow, mul_le_mul_of_nonneg_left hstep (show 0 ≤ C * Real.sqrt t by positivity),
    mul_le_mul_of_nonneg_right hp ht'.le]

/-- Transport `a J(t)/t` rather than `J(t)`: the multiplier of the tilt
error lies in `[0,1]` throughout the integration interval. -/
theorem first (hc : 0 ≤ C) (hh : 0 < h) (J : ℝ → ℝ) (hd : Differentiable ℝ J)
    (hr : ∀ t, 0 < t → t ≤ h → J t - C * Real.sqrt t ≤ t * deriv J t) :
    J ((1-1/4)*h) ≤ (1-1/4)*J h + C * Real.sqrt h / 2 := by
  let a := (1-1/4)*h
  have ha : 0 < a := by unfold a; linarith
  have hi := integrate hc hh (fun t => a * J t / t) (by
    intro t ht
    have ht' := ha.trans_le ht.1
    have hf : HasDerivAt (fun s => a * J s / s) ((a * deriv J t * t - a * J t * 1) / t ^ 2) t :=
      ((hd t).hasDerivAt.const_mul a).div (hasDerivAt_id' t) ht'.ne'
    refine ⟨hf.differentiableAt, ?_⟩
    rw [hf.deriv]
    have hlow := mul_le_mul_of_nonneg_left (hr t ht' ht.2) ha.le
    have hmul := mul_le_mul_of_nonneg_right (show a ≤ t from ht.1)
      (show 0 ≤ C * Real.sqrt t by positivity)
    field_simp
    linarith only [hlow, hmul])
  change a * J a / a ≤ a * J h / h + _ at hi
  rw [mul_div_cancel_left₀ _ ha.ne', show a * J h / h = (1-1/4)*J h from by
    unfold a; field_simp] at hi
  exact hi

end TransportIncrement

#print axioms TransportIncrement.first
