module

public import FormulaComposition.GrowingBlocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace FormulaComposition.Blocks

open Real Finset
open scoped Classical

/-- One moderate block with enough slack suffices for the given ε. -/
theorem theorem4_growing_of_poor {s : ℕ} (hs : 36 ≤ s) {d ε : ℝ} (hd : 0 < d)
    (hgap : 1 / 5 - ε < d) (hp : FixedPoor s (2 + d)) : Growing (11 / 5 - ε) :=
  growing_of_poor (by omega) (by linarith) (by linarith) hp

/-- Theorem 4, part 2, from the fixed-size consequences of δ_max(s) → 1/5.
Only one s is needed per d, not a tail bound for a varying block size. -/
theorem theorem4_growing
    (hf : ∀ d : ℝ, 0 < d → d < 1 / 5 → ∃ s : ℕ, 36 ≤ s ∧ FixedParity s (2 + d))
    (ε : ℝ) (hε : 0 < ε) : Growing (11 / 5 - ε) := by
  let d := 1 / 5 - min (ε / 2) (1 / 10)
  have hd : 0 < d := by unfold d; linarith [min_le_right (ε / 2) (1 / 10)]
  have hd' : d < 1 / 5 := sub_lt_self _ (by positivity)
  obtain ⟨s, hs, hp⟩ := hf d hd hd'
  exact theorem4_growing_of_poor hs hd (by unfold d; linarith [min_le_left (ε / 2) (1 / 10)]) hp.poor

/-- The loss in the fixed theorem is additive in the quintet budget, not per table. -/
theorem theorem7_growing_of_poor {η ε : ℝ} (hη : η < 1) (hgap : η < 5 * ε)
    (hp : FixedPoor 5 (2 - η / 5)) : Growing (2 - ε) :=
  growing_of_poor (by decide) (by linarith) (by linarith) hp

/-- Exact computation at size five with the rate of Theorem 7, part 1. -/
theorem theorem7_growing_of_fixed
    (hf : ∀ η : ℝ, 0 < η → η < 1 → ∃ u₀ : ℕ, ∀ u ≥ u₀,
      prob (fun R : Tables 5 (Bits u) => Easy R ((10 - η) * 2 ^ u / logb 2 u)) ≤
        (2 : ℝ) ^ (-(η / 25) * 2 ^ u)) (ε : ℝ) (hε : 0 < ε) : Growing (2 - ε) := by
  let η := min (5 * ε / 2) (1 / 2)
  have hη : 0 < η := by unfold η; positivity
  have hη' : η < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hgap : η < 5 * ε := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨u₀, h⟩ := hf η hη hη'
  apply theorem7_growing_of_poor hη' hgap
  apply FixedParity.poor
  refine ⟨η / 25, by positivity, u₀, fun u hu => ?_⟩
  rw [show linearBudget (2 - η / 5) 5 u = (10 - η) * 2 ^ u / logb 2 u by
    unfold linearBudget; push_cast; ring]
  exact h u hu

/-- The noisy failure event counts inputs and allows either polarity of the target. -/
def NoisyEasy {k u : ℕ} (R : Tables k (Bits u)) (L errors : ℝ) : Prop :=
  ∃ (f : RawFormula (Coord k u)) (b : Bool), f.leaves ≤ L ∧
    ((univ.filter fun x => f.eval (flatten x) ≠ xor b (xorValue R x)).card : ℝ) ≤ errors

theorem Easy.noisy {k u : ℕ} {R : Tables k (Bits u)} {L errors : ℝ} (he : Easy R L)
    (h : 0 ≤ errors) : NoisyEasy R L errors := by
  obtain ⟨f, hf, hx⟩ := he
  exact ⟨f, false, hf, by simpa [hx] using h⟩

/-- Theorem 7, growing part, from just the k = 5 instance of its noisy statement. -/
theorem theorem7_growing
    (hf : ∀ η : ℝ, 0 < η → η < 1 → ∃ u₀ : ℕ, ∀ u ≥ u₀,
      prob (fun R : Tables 5 (Bits u) => NoisyEasy R ((10 - η) * 2 ^ u / logb 2 u)
        (((2 : ℝ) ^ u) ^ (1 / 40 : ℝ) * ((2 : ℝ) ^ u) ^ (4 : ℕ))) ≤
        (2 : ℝ) ^ (-(η / 25) * 2 ^ u)) (ε : ℝ) (hε : 0 < ε) : Growing (2 - ε) := by
  refine theorem7_growing_of_fixed (fun η hη hη' => ?_) ε hε
  obtain ⟨u₀, h⟩ := hf η hη hη'
  refine ⟨u₀, fun u hu => le_trans (prob_mono ?_) (h u hu)⟩
  intro R he
  exact Easy.noisy he (by positivity)

end FormulaComposition.Blocks

#print axioms FormulaComposition.Blocks.theorem4_growing_of_poor
#print axioms FormulaComposition.Blocks.theorem4_growing
#print axioms FormulaComposition.Blocks.theorem7_growing_of_poor
#print axioms FormulaComposition.Blocks.theorem7_growing_of_fixed
#print axioms FormulaComposition.Blocks.theorem7_growing
