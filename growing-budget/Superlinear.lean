import FormalEntropy
import LiftedMoment

/-! The size–density inequality and time lower bound with all estimates
instantiated. The full-width deadline counts tests on all input positions. -/
namespace GrowingBudget
open Real Filter

private theorem arithmetic : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop, FourierEstimate C m :=
  ⟨24, by norm_num, Eventually.of_forall fourier_estimate⟩

theorem size_density :
    ∀ᶠ m : ℕ in atTop, ∀ K : ℝ, 1 ≤ K → ∀ {N T : ℕ} (P : Program m N),
      (T:ℝ) ≤ K*m → P.Sound T → (P.accepted T).Nonempty → (m:ℝ) / tower K ≤ P.cost T :=
  finite_deadline eventual_entropy arithmetic

theorem superlinear (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {N T : ℕ} (P : Program n N),
      N ≤ n^d → P.TestsPrimes T →
      (1 / 10^14 : ℝ) * (n * log (log n) / (log (log (log n)))^2) ≤ T :=
  deadline_bound eventual_entropy arithmetic d

#print axioms size_density
#print axioms superlinear
end GrowingBudget
