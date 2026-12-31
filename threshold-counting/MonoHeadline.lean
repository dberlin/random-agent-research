module

public import MonoTheorem1
public import MonoSketchClock

@[expose] public section

/-!
# MONO headline: axiom audit and a nonvacuity check

`#print axioms` on the two headline theorems of the succinct monomial model, and a concrete
instance showing the hypotheses of Theorem 1 are satisfiable.
-/

namespace ThresholdCounting

/-- A one-variable, one-monomial, one-comparison instance. -/
def exMono : ∀ _ : Fin 1, Fin 1 → Monomial (Fin 1) := fun _ _ => ⟨1, [(0, 1)]⟩

lemma exHd (c : Cube) : ∀ i j, ((exMono i j).support c).card ≤ 1 := fun i j =>
  le_trans (Finset.card_filter_le _ _) (by simp)

/-- The hypotheses of `monomial_bit_cost` are satisfiable. -/
example (c : Cube) :
    (cmonoSolve c (Sketch.ordFin 1) (Sketch.ordFin 1) (fun _ => Sketch.ordFin 1) exMono
        (exHd c) (fun _ => 0) (ε := 1) one_pos).cost ≤
      (monoInputSize (Sketch.ordFin 1) (Sketch.ordFin 1) (fun _ => Sketch.ordFin 1) exMono
        (fun _ => 0) 1 + ⌈1 / (1 : ℚ)⌉₊) ^ (55860 * 2 ^ 1) :=
  (monomial_bit_cost c (Sketch.ordFin 1) (Sketch.ordFin 1) (fun _ => Sketch.ordFin 1) exMono
    (exHd c) (fun _ => 0) one_pos le_rfl).2.2.2

#print axioms ThresholdCounting.mono_bit_cost
#print axioms ThresholdCounting.monomial_bit_cost
#print axioms ThresholdCounting.mono_width_minimal
#print axioms ThresholdCounting.monoSolve_spec
#print axioms ThresholdCounting.MonoSketch.cmsketch_val
#print axioms ThresholdCounting.MonoSketch.cmsketch_cost
#print axioms ThresholdCounting.MonoSketch.monomial_parity_sketch_bit_cost

end ThresholdCounting
