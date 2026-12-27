module

public import Thm7_Short
public import Thm7_Depth4F
public import Thm7_Depth5F
public import Thm7_Linear
public import Thm7_OddSet
public import Thm7_Cover

/-! # Shared information and linear wires: Theorem 7 and its entropy consequences -/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset Thm7
open scoped Classical

universe uG

/-- Linear total cost, including literal and output occurrences. -/
theorem theorem7Linear : Theorem7Linear.{uG} := theorem7Linear_of_depth4 theorem7Depth4

/-- The four per-message estimates and the linear-total-wire case. -/
theorem theorem7 : Theorem7.{uG} :=
  ⟨theorem7Depth4, theorem7Depth5Reach, theorem7Depth4Frac, theorem7Depth5Frac, theorem7Linear⟩

/-- The Shannon lower bound at constant advantage. -/
theorem theorem7EntropyLower : Theorem7EntropyLower.{uG} :=
  theorem7EntropyLower_of_linear theorem7Linear

/-- The sharp order of Shannon entropy for linear total wires. -/
theorem theorem7Entropy : Theorem7Entropy.{uG} :=
  ⟨theorem7EntropyLower, theorem7EntropyUpper⟩

/-- The finite-support Rényi and Shannon inequalities, for any one of the per-total bounds. -/
theorem theorem7EntropyBounds {b B d : ℕ} {G : Type uG} [AddCommGroup G]
    (u : (Fin B → Word b) → G) (v : (Word b → Bool) → G) (Cf : G → Circuit b B d)
    {K₀ s : ℝ} (hK : 0 < K₀) (hK' : K₀ < 1) (hs : 0 ≤ s) (hs' : s < 1)
    (h : ∀ w, term u v (Cf w) w ≤ min (prob u v w) K₀) :
    selCorr u v Cf ≤ ∑ w ∈ totals u v, min (prob u v w) K₀ ∧
    (∑ w ∈ totals u v, min (prob u v w) K₀) ≤
      (K₀ * 2 ^ renyiEntropy (fun w : ↥(totals u v) => prob u v w.1) s) ^ (1-s) ∧
    (selCorr u v Cf - K₀) / (1 - K₀) * Real.logb 2 (1 / K₀) ≤ msgEntropy u v := by
  refine ⟨(selCorr_le_sum_term u v Cf).trans (sum_le_sum fun w _ => h w), ?_,
    msgEntropy_ge_of_term_le u v Cf hK hK' h⟩
  rw [← sum_coe_sort (totals u v) (fun w => min (prob u v w) K₀)]
  refine sum_min_le_renyiEntropy (fun w : ↥(totals u v) => prob u v w.1)
    (fun w => prob_nonneg u v w.1) ?_ hK hs hs'
  rw [sum_coe_sort (totals u v) (prob u v), sum_prob]

end SelectiveLookup

#print axioms SelectiveLookup.theorem7
#print axioms SelectiveLookup.theorem7Entropy
#print axioms SelectiveLookup.theorem7EntropyBounds
#print axioms SelectiveLookup.theorem7FracSharp
#print axioms SelectiveLookup.theorem7Cover
#print axioms SelectiveLookup.theorem7FracEntropy
