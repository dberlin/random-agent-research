module

public import Theorem1
public import Theorem7
public import AC0Family
public import ConstMask
public import Prop9

@[expose] public section

/-!
Headline statements of the paper, collected.

* `spec1_ac0`, `spec2_ac0`: both families have explicit constant-depth AND/OR circuits with
  `O(N)` wires (`AC0Family.lean`).
* `theorem1_tradeoff`, `theorem1`: Theorem 1.
* `corollary2`, `corollary2_bottom`, `corollary2_const`: Corollary 2.
* `theorem7`, `theorem7_union`, `theorem7_quadratic`: Theorem 7.
* `corollary8`: Corollary 8.
* `proposition9`: Proposition 9.
-/

namespace VectorScores

/-- The model is not vacuous: every Boolean function has a representation (with no bottom or
middle gates and one ternary score per input), so the hypotheses of the lower bounds are
satisfiable. -/
theorem exists_rep {N : ℕ} (f : (Fin N → Bool) → Bool) :
    ∃ R : Rep (Fin N) Empty Empty Unit (Fin N), ∀ x, R.eval x = f x := by
  refine ⟨{ bottom := fun g => g.elim, midBot := fun _ _ => 0, midIn := fun _ _ => 0,
            midOff := fun _ => 0, midAcc := fun _ _ => false, binMid := fun _ _ => 0,
            binBot := fun _ _ => 0, binIn := fun _ _ => 0, binOff := fun _ => 0,
            terMid := fun _ _ => 0, terBot := fun _ _ => 0,
            terIn := fun d v => if v = d then 1 else 0, terOff := fun _ => 0,
            table := fun _ t => f fun v => decide (t v = 1) }, fun x => ?_⟩
  simp only [Rep.eval, Rep.terScore, Finset.univ_eq_empty, Finset.sum_empty, add_zero, zero_add,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  congr 1
  funext v
  cases x v <;> simp [bitv]

end VectorScores

#print axioms VectorScores.spec1_ac0
#print axioms VectorScores.spec2_ac0
#print axioms VectorScores.theorem1_tradeoff
#print axioms VectorScores.theorem1
#print axioms VectorScores.corollary2
#print axioms VectorScores.corollary2_bottom
#print axioms VectorScores.theorem7
#print axioms VectorScores.theorem7_union
#print axioms VectorScores.theorem7_quadratic
#print axioms VectorScores.corollary8
#print axioms VectorScores.spec1_famN_not_const
#print axioms VectorScores.corollary2_const
#print axioms VectorScores.proposition9
#print axioms VectorScores.exists_rep
