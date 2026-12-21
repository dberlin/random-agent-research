import Mathlib
import Headline
import Superadditive

/-!
# The headline theorems without the genus-superadditivity hypothesis

`Superadditive.lean` proves `genusSuperadditive : GenusSuperadditive` for the combinatorial
(rotation-system) genus of `Circuit.lean`.  The two headline theorems of `Headline.lean`
therefore hold with the planar simulator `S : PlanarSimulator w` as their only assumed input.
-/

namespace GenusReadBounds

open Real

/-- **Headline theorem, with genus superadditivity proved.**  The only remaining assumption is
the planar simulator `S : PlanarSimulator w` (P2-Proof §1; not machine-checked). -/
theorem genus_read_lower_bound' (w : ℕ) (S : PlanarSimulator w) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ (C : LCircuit A5 n w) (t : ℕ) (o : Fin w) (φ : A5 → Bool),
        t < C.depth → (∃ g g', φ g ≠ φ g') →
        (∀ x : Fin n → A5, C.value x t o = φ (List.ofFn x).prod) →
        c * (n : ℝ) *
            min (logb 2 (logb 2 n)) (logb 2 n / logb 2 ((C.genus : ℝ) + 2))
          ≤ (C.litCount : ℝ) :=
  genus_read_lower_bound w genusSuperadditive S

/-- **Corollary, with genus superadditivity proved**: a linear literal count forces polynomial
genus.  The only remaining assumption is the planar simulator `S : PlanarSimulator w`. -/
theorem linear_reads_force_polynomial_genus' (w : ℕ) (S : PlanarSimulator w) :
    ∃ c : ℝ, 0 < c ∧ ∀ lam : ℝ, 0 < lam → ∃ n₁ : ℕ, ∀ n : ℕ, n₁ ≤ n →
      ∀ (C : LCircuit A5 n w) (t : ℕ) (o : Fin w) (φ : A5 → Bool),
        t < C.depth → (∃ g g', φ g ≠ φ g') →
        (∀ x : Fin n → A5, C.value x t o = φ (List.ofFn x).prod) →
        (C.litCount : ℝ) ≤ lam * (n : ℝ) →
        (n : ℝ) ^ (c / lam) ≤ (C.genus : ℝ) + 2 :=
  linear_reads_force_polynomial_genus w genusSuperadditive S

end GenusReadBounds

#print axioms GenusReadBounds.genusSuperadditive
#print axioms GenusReadBounds.genus_read_lower_bound'
#print axioms GenusReadBounds.linear_reads_force_polynomial_genus'
