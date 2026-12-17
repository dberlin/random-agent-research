module
public import DepthProofTree

@[expose] public section
namespace Oracle.PH
open Word Filter

namespace Depth

/-- No uniformity assumption on the formula. Coordinates outside the leaves
are fixed by the finite probability space, so locality is not needed. -/
theorem finite_hierarchy {m k w r : ℕ} {τ ε : ℝ} (h : Parameters m k w r τ ε)
    (side : Bool) (f : Predicate) (hf : Shape w (k+2) (!side) f) :
    (prob (leafCount (k+1) m) (fun A => f A == readOnce (k+1) m side A) : ℝ) ≤
      1/2 + (k+4:ℝ)*ε := by
  rw [prob_fair,fair_reindex (index m k)]
  change fair (fun x => ind ((f (tape x) == readOnce (k+1) m side (tape x)) = true)) ≤ _
  simp only [beq_iff_eq,target_eq]
  have e := trimmed_estimate (tape_coding m k) hf r (fun x => (stack m k).eval side (allOnes x))
    (1/2 + (k+3:ℝ)*ε) (uniform_bound h side)
  exact e.trans (by change 1/2 + ((k:ℝ)+3)*ε + (w:ℝ)^(k+1)*δ r ≤ _; linarith only [h.loss])

end Depth

/-- Average-case opposite-root lower bound at the same depth as the target.
The same exponent denominator works for all fixed depths; the threshold
for the bottom fan-in can depend on depth. -/
theorem depth_hierarchy_estimate : DepthHierarchyEstimate := by
  intro k hk side
  cases k with
  | zero => omega
  | succ d =>
    obtain ⟨N,hN⟩ := eventually_atTop.mp (Depth.params d)
    refine ⟨128,by decide,N,fun m hm f _ hf => ?_⟩
    obtain ⟨hp,he⟩ := hN m hm
    have H := (Depth.finite_hierarchy hp side f hf).trans (add_le_add le_rfl he)
    apply (Rat.cast_le (K := ℝ)).mp
    unfold reserve
    push_cast
    exact H

#print axioms Depth.finite_hierarchy
#print axioms depth_hierarchy_estimate
end Oracle.PH
