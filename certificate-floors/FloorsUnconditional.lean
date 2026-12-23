import FloorsExampleResult
import FloorsVolume
import FloorsGreedy

/-! Greedy, not necessarily affine. No assumption that any suitable code,
linear or otherwise, exists. -/
namespace Floors.Matching
open Finset

lemma exists_row {j : ℕ} (hj : 3 ≤ j) : ∃ P : Gate (Fin (100*j)), RowOK j P := by
  have cap := (small_le (k := 100*j) (j := j)).trans (volume hj)
  apply greedy (by omega)
  exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.add_le_add_right
    (tasks_le.trans (Nat.mul_le_mul_right _ cap)) _) cap) (volume_budget hj)

/-- Both certificate floors, exact sensitivity, full degree and depth, and
matching uniform fractional and block-sensitivity estimates, simultaneously. -/
theorem separation {j k : ℕ} (hj : 3 ≤ j) (hk : k = 100*j) :
    ∃ F : Gate (Scope k),
    Fintype.card (Scope k) = k^4 ∧
    (∀ d, (DegreeLE F d ↔ k^4 ≤ d) ∧ (DepthLE F d ↔ k^4 ≤ d)) ∧
    (∀ b, ∃ c, IsLeast (costs F b) c ∧ k^3 < 100^2*c ∧ c ≤ k^3) ∧
    (∀ x, ∃ S, Forces F x S ∧ #S = k^4) ∧
    (∃ x, F x = false ∧ ∀ S, Forces F x S → k^2*j^2 < #S) ∧
    (∀ x, #(pivots F x) ≤ k^2) ∧
    (∀ b, ∃ x, F x = b ∧ #(pivots F x) = k^2) ∧
    (∀ x, Budget F x (201^2 * k^2)) ∧
    (∀ x B, Packing F x B → #B ≤ 201^2*k^2) ∧
    (∀ b, ∃ x B, F x = b ∧ Packing F x B ∧ #B = k^2 ∧
       ∀ w, Charges F x w → (k:ℝ)^2 ≤ ∑ i, w i) := by
  subst k
  obtain ⟨P,a⟩ := exists_row hj
  exact ⟨f P,matching_family a hj rfl⟩

end Floors.Matching
