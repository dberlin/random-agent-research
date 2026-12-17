module
public import DepthProof
public import FoolProof

@[expose] public section
namespace Oracle.PH
open Word

/-- Theorem 1 and the collapse corollary. The same exact martingale and
    tally support work for every oracle and every positive level. -/
theorem oracle_immunity :
    CommonSupport ∧ Schedule.PolynomialEvaluation single ∧ single empty = 1 ∧ Fair single ∧
    (∀ w, 0 < single w ∧ single w ≤ 2^len w ∧
      ∃ z : ℕ, z ≤ 2^(len w + places (len w)) ∧ single w = z / (2:ℚ)^places (len w)) ∧
    (∀ A, ¬ Wins single A → (∀ k, 1 ≤ k → Dual A k ∧ ManyErrors A k) ∧
      (∀ k, 1 ≤ k → level A k true ≠ level A k false) ∧ ¬ collapse A) ∧
    (∀ A, collapse A ∨ level A 1 true = level A 1 false → Wins single A) :=
  endpoint depth_hierarchy_estimate fooling_estimate

#print axioms oracle_immunity
end Oracle.PH
