module

public import LiftPrinted
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section
noncomputable section
namespace PartialComposition.Pattern
open scoped Classical
variable {I : Type} {f : Promise (Cube I)}
local notation "X" => Alice I (Fin 2)
local notation "Y" => Bob I (Fin 2)

/-- Probability of answering true. Only success is restricted to legal pairs. -/
def Success (f : Promise (Cube I)) (p : X → Y → ℝ) :=
  (∀ x y, 0 ≤ p x y ∧ p x y ≤ 1) ∧
  ∀ x y b, f (gadget x y) = some b → 2/3 ≤ if b then p x y else 1-p x y

def bias (p : X → Y → ℝ) : Matrix X Y ℝ := Matrix.of fun x y => 2*p x y-1

lemma Success.valid {p : X → Y → ℝ} (h : Success f p) : Valid f (1/3) (bias p) := by
  constructor
  · intro x y
    change |2*p x y-1| ≤ 1
    exact abs_le.mpr ⟨by linarith only [h.1 x y],by linarith only [h.1 x y]⟩
  · intro x y b hb
    have ht := h.2 x y b hb
    change 1/3 ≤ sgn b * (2*p x y-1)
    cases b <;> norm_num [sgn] at ht ⊢ <;> linarith

variable [Fintype I]

lemma Lower.log_bound (h : Lower f) {R : Matrix X Y ℝ} (v : Valid f (1/3) R) :
    (bdeg f:ℝ)/26-3 ≤ Real.logb 2 (gamma₂ R) := by
  have ht := (h R v).1
  have hp : 0 < gamma₂ R := lt_of_lt_of_le (by positivity) ht
  apply (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ) < 2) hp).mpr
  rw [Real.rpow_sub (by norm_num),show (2:ℝ)^(3:ℝ) = 8 by norm_num]
  linarith only [ht,show 0 < (2:ℝ)^((bdeg f:ℝ)/26) by positivity]

/-- The only externally supplied inequality is the Linial–Shraibman
    communication bound on the very same acceptance probabilities. -/
theorem Lower.communication (h : Lower f) {p : X → Y → ℝ} (success : Success f p)
    {a : ℝ} {c : ℕ} (protocol : gamma₂ (bias p) ≤ (2:ℝ)^(a*((c:ℝ)+1))) :
    (bdeg f:ℝ)/26 - 3 ≤ a*((c:ℝ)+1) := by
  have ht := (h (bias p) success.valid).1
  have hp : 0 < gamma₂ (bias p) := lt_of_lt_of_le (by positivity) ht
  exact (h.log_bound success.valid).trans
    ((Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) hp).mpr protocol)

end PartialComposition.Pattern
