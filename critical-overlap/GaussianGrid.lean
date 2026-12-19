module
public import GridLaw
public import Mathlib.Probability.BrownianMotion.Basic

@[expose] public section
namespace CriticalOverlap
noncomputable section
open MeasureTheory ProbabilityTheory Finset PaperLib.Probability.Concentration
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

def gridIncrements (W : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) (i : Fin n) :=
  W (↑(i.val + 1)) ω - W i.val ω

lemma gridIncrements_law (hW : IsPreBrownianReal W P) (n : ℕ) :
    HasLaw (gridIncrements W n) (stdGaussPi n) P := by
  have hind : iIndepFun (fun i ω => gridIncrements W n ω i) P :=
    hW.hasIndepIncrements n (fun j => (j.val : ℝ≥0)) (fun _ _ hij => Nat.cast_le.mpr hij)
  refine hind.hasLaw_pi (μ := fun _ => gaussianReal 0 1) fun i => ?_
  simpa only [gridIncrements, Nat.cast_add, Nat.cast_one] using (hW.shift i.val).hasLaw_eval 1

omit [MeasurableSpace Ω] in
lemma prefixSum_gridIncrements (h0 : ∀ ω, W 0 ω = 0) (n : ℕ) (ω : Ω) (j : Fin (n+1)) :
    prefixSum n j.val (gridIncrements W n ω) = W j.val ω := by
    calc
      _ = ∑ k ∈ range j.val, (W (↑(k + 1)) ω - W k ω) := by
        rw [prefixSum_def]
        refine sum_bij (fun i _ => i.val) (fun _ hi => mem_range.mpr (mem_filter.mp hi).2)
          (fun _ _ _ _ he => Fin.ext he) ?_ (fun _ _ => rfl)
        intro k hk
        have hkj := mem_range.mp hk
        exact ⟨⟨k, hkj.trans_le (Nat.le_of_lt_succ j.isLt)⟩,
          mem_filter.mpr ⟨mem_univ _, hkj⟩, rfl⟩
      _ = W j.val ω := by
        rw [sum_range_sub (fun k : ℕ => W k ω) j.val, Nat.cast_zero, h0, sub_zero]

/-- The Gaussian walk stays below the barrier exactly as often as Brownian motion
sampled at integer times, including time zero. -/
theorem brownian_grid (hW : IsPreBrownianReal W P) (h0 : ∀ ω, W 0 ω = 0) (n : ℕ) (h : ℝ) :
    (stdGaussPi n).real (grid n h) = P.real {ω | ∀ j : Fin (n+1), W (j.val : ℝ≥0) ω ≤ h} := by
  simpa only [grid, prefixSum_gridIncrements h0] using ((gridIncrements_law hW n).measureReal_eq
    (p := fun x => ∀ j : Fin (n+1), prefixSum n j.val x ≤ h) (measurableSet_grid n h)).symm

end
end CriticalOverlap
