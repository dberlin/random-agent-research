module

public import Theorem7Statement
public import CubeTilt

/-!
# Theorem 7: the trivial bound `p_w`

`term_le_prob`: `|E[1[u+v=w] C_w F]| ≤ p_w`, since the signs have absolute value
one. `term_le_min`: a bound `K₀` on the term gives `min (p_w, K₀)`. Used for each
of the four assertions.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped BigOperators Classical

noncomputable section

namespace Thm7

variable {b B d : ℕ}

theorem term_le_prob {G : Type*} [AddCommGroup G] (u : (Fin B → Word b) → G)
    (v : (Word b → Bool) → G) (C : Circuit b B d) (w : G) : term u v C w ≤ prob u v w := by
  unfold term prob
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun x _ => ?_)
  rw [abs_mul, abs_mul, abs_tableSign, one_mul, Finset.abs_prod]
  simp only [abs_tableSign, prod_const_one, mul_one]
  split_ifs <;> simp

theorem term_le_min {G : Type*} [AddCommGroup G] (u : (Fin B → Word b) → G)
    (v : (Word b → Bool) → G) (C : Circuit b B d) (w : G) {K₀ : ℝ} (h : term u v C w ≤ K₀) :
    term u v C w ≤ min (prob u v w) K₀ :=
  le_min (term_le_prob u v C w) h

end Thm7

end

end SelectiveLookup
