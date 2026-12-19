module
public import CriticalOverlap

@[expose] public section
namespace CriticalOverlap
noncomputable section
open Finset
open scoped Classical

variable {n : ℕ} (p : Source n)

/-- The prefix capacities cut out a closed subset of the compact box of
subweights. The zero packing witnesses nonemptiness for every mask. -/
theorem packing_attained (m : Mask n) :
    ∃ w, feasible p m w ∧ ∀ v, feasible p m v → (∑ x, v x) ≤ ∑ x, w x := by
  have hc : IsCompact {w | feasible p m w} := by
    have he : {w | feasible p m w} = Set.Icc (0 : Bits n → ℝ) (mass p) ∩
        ⋂ x, ⋂ t, {w | load m w x t ≤ 1} := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Icc, Set.mem_iInter,
        feasible, and_assoc]
      rfl
    rw [he]
    apply isCompact_Icc.inter_right
    refine isClosed_iInter fun x => isClosed_iInter fun t => isClosed_le ?_ continuous_const
    unfold load cell
    exact continuous_const.mul (continuous_finsetSum _ fun y _ => continuous_apply y)
  have hz : {w | feasible p m w}.Nonempty := by
    refine ⟨fun _ => 0, fun _ => le_rfl, fun x => (mass_pos p x).le, ?_⟩
    intro x t
    simp [load, cell]
  have hs : Continuous (fun w : Bits n → ℝ => ∑ x, w x) :=
    continuous_finsetSum _ fun x _ => continuous_apply x
  obtain ⟨w, hw, hmax⟩ := hc.exists_isMaxOn hz hs.continuousOn
  exact ⟨w, hw, fun _ hv => hmax hv⟩

variable (μ : Mask n → ℝ)

/-- Average of the maximum packing masses, optimizing separately for each mask. -/
def K : ℝ := average μ (fun m => ∑ x, (packing_attained p m).choose x)

/-- One deterministic encoder, selected without access to the realized mask,
achieves at least this fraction of the mask-wise optimum. -/
theorem packing_sandwich (hμ : ∀ m, 0 ≤ μ m) :
    K p μ / (4 * (n+1 : ℝ)) ≤ bestOverlap p μ ∧ bestOverlap p μ ≤ K p μ := by
  constructor
  · obtain ⟨f, hf, h⟩ := packing_lower p μ hμ (fun m => (packing_attained p m).choose)
      (fun m => (packing_attained p m).choose_spec.1)
    exact h.trans ((attained p μ).choose_spec.2 f hf)
  · obtain ⟨w, hw, he⟩ := packing_upper p μ (attained p μ).choose_spec.1.causal
    unfold bestOverlap
    rw [← he]
    exact sum_le_sum fun m _ => mul_le_mul_of_nonneg_left
      ((packing_attained p m).choose_spec.2 (w m) (hw m)) (hμ m)

end
end CriticalOverlap
