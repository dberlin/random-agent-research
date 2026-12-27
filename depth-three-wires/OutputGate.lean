import Mathlib
import OutputGate.Algebra
import OutputGate.Engine
import OutputGate.Headline
import OutputGate.Boxes
import OutputGate.Uniform

/-!
# Section 7, "The output gate": other accepting sets

The lower bound of Theorem 2 for circuits whose output gate accepts a set `A ⊆ ZMod m` such that
some polynomial of degree at most `Δ` over `ZMod m` is nonzero exactly on `A`, or exactly off `A`.

* `GCircuit.outP`, `GCircuit.outSet` (`OutputGate/Algebra.lean`): the output of a circuit whose
  top gate applies a polynomial test, respectively accepts a set.
* `poly_products`, `card_polyIdx_le`, `exists_poly_products`, `diagonal_bound_poly`
  (`OutputGate/Algebra.lean`): if `D` is a sum of `|I|` products then the entrywise matrix `p(D)`
  is a sum of at most `(|I| + 1) ^ Δ` products, and Lemma 7 applies to it.
* `engineP` (`OutputGate/Engine.lean`): Theorem 5 with condition (3) replaced by
  "`p(top residue) ≠ 0` iff `x = λ(z)`"; conclusion
  `2 ^ k ≤ (smallSets k a + 1) * (⌈log₂ m⌉ * (m * nMW + 3) ^ Δ)`.
* `headline_outP`, `headline_outSet`, `headline_outSet_not` (`OutputGate/Headline.lean`):
  Theorem 2 (fixed `d`, exponent `alpha`) for these output gates, constant depending on `m, d, Δ`.
* `headline_outP_uniform` (`OutputGate/Uniform.lean`): the same with the explicit constant, for
  all `d ≥ 1` with `2 ^ 17 * 576 ^ d ≤ n`, and a threshold depending only on `m` and `Δ`.
* `box_poly`, `box_poly_lt`, `mod_divisor_poly`, `headline_box`, `headline_mod_divisor`
  (`OutputGate/Boxes.lean`): for squarefree `m`, complements of boxes under the Chinese remainder
  isomorphism are nonzero sets of polynomials of degree at most `(largest prime factor) - 1`;
  the bound for output gates accepting a box or its complement, and for an output gate counting
  modulo a divisor of `m`.
-/

namespace DepthThree

open Polynomial

/-- Sanity check that the hypotheses of `headline_outP` are satisfiable: with `pol = X` and
`Δ = 1` it gives back the statement of `headline_local` (Theorem 2 for fixed `d`). -/
theorem headline_local_of_outP (m : ℕ) (hm : 2 ≤ m) (d : ℕ) (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ f : alternatingGroup (Fin 5) → Bool,
      (∃ g g', f g ≠ f g') → ∀ Γ : GCircuit m (Fin n → alternatingGroup (Fin 5)), Γ.Local d →
        (∀ w, Γ.out w = f (List.ofFn w).prod) →
        c * (n : ℝ) ^ 2 / (Real.logb 2 n) ^ alpha ≤ (Γ.wires : ℝ) := by
  obtain ⟨c, hc, n₀, h⟩ := headline_outP m hm d hd 1
  exact ⟨c, hc, n₀, fun n hn f hf Γ hloc hΓ =>
    h n hn f hf X natDegree_X_le Γ hloc (fun w => by rw [Γ.outP_X, hΓ])⟩

end DepthThree

#print axioms DepthThree.poly_products
#print axioms DepthThree.card_polyIdx_le
#print axioms DepthThree.exists_poly_products
#print axioms DepthThree.diagonal_bound_poly
#print axioms DepthThree.engineP
#print axioms DepthThree.local_coreP
#print axioms DepthThree.core_localP
#print axioms DepthThree.headline_outP
#print axioms DepthThree.headline_outP_uniform
#print axioms DepthThree.headline_outSet
#print axioms DepthThree.headline_outSet_not
#print axioms DepthThree.headline_local_of_outP
#print axioms DepthThree.box_poly
#print axioms DepthThree.box_poly_lt
#print axioms DepthThree.mod_divisor_poly
#print axioms DepthThree.headline_box
#print axioms DepthThree.headline_mod_divisor
