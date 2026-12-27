module

public import MarginCompact
public import MarginLeverage

@[expose] public section

namespace MixedMargin.Flat

open Finset Leverage

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Submodule ℝ (EuclideanSpace ℝ ι))

/-- The spent-leverage lemma for an arbitrary real subspace and unequal caps. -/
theorem flatten {ε : ι → ℝ} (hε : ∀ i, 0 < ε i) :
    ∃ (w : ι → ℝ) (E : Finset ι), (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧
      (∀ i, i ∈ E ↔ w i ≠ 1) ∧ (∀ i, p U w i ≤ ε i) ∧
      (∑ i ∈ E, ε i) + (∑ i ∈ Eᶜ, p U w i) ≤ (Module.finrank ℝ U : ℝ) := by
  classical
  have h : Compact.Profile (fun (x : U) (i : ι) => x.val i) (p U) (Module.finrank ℝ U) :=
    ⟨p_nonneg U, fun w i x => sq_le_p_mul U w x i, fun w i _ => p_le U w i,
      sum_p_one_le U, sum_p_mul_le U⟩
  obtain ⟨w, hw, hc, hb⟩ := h.flatten hε
  let E := univ.filter fun i => w i ≠ 1
  have he (i : ι) : i ∈ E ↔ w i ≠ 1 := by simp [E]
  refine ⟨w, E, hw, he, hc, ?_⟩
  rw [← sum_add_sum_compl E] at hb
  refine le_trans (le_of_eq (congrArg₂ (· + ·) ?_ ?_)) hb
  · exact sum_congr rfl fun i hi => (ite_eq_right ((he i).mp hi)).symm
  · refine sum_congr rfl fun i hi => ?_
    have hi' : w i = 1 := by simpa [E] using hi
    simp [hi']

end MixedMargin.Flat
