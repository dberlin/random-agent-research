module

public import LiteralAllocation
public import SharedLimit

@[expose] public section
noncomputable section
namespace Multi.OracleReplay
open Filter Asymptotics Multi.LadderRounding Multi.TwistedLadder

/-- Theorem 12 with unrestricted literal budgets. The allocation depends
    solely on the number of vertices, and the level condition is derived.
    There is no separate lower-bound or circuit premise on scalar rows. -/
theorem no_literal_reduction {ι : Type*} {l : Filter ι} (P : ι → Params)
    {u v p a span : ι → ℕ} {C : ℕ} {c : ℝ}
    (hn : Tendsto (fun i => (P i).n) l atTop) (hc : 0 < c) (hC : 2 ≤ C)
    (linear : ∀ᶠ i in l, c*((P i).n:ℝ) ≤ (P i).b)
    (positive : ∀ᶠ i in l, 1 ≤ p i) (arity : ∀ᶠ i in l, 1 ≤ u i)
    (width : ∀ᶠ i in l, (u i:ℝ) ≤ C*Real.logb 2 (P i).n ∧
      (v i:ℝ) ≤ C*Real.logb 2 (P i).n)
    (probes : (fun i => (p i:ℝ)) =o[l] (fun i => probeLimit (P i).n))
    (gates : (fun i => (a i:ℝ)) =o[l] (fun i => priceLimit (P i).n (P i).b (p i)))
    (spread : (fun i => (span i:ℝ)) =o[l] (fun i => priceLimit (P i).n (P i).b (p i))) :
    ∀ᶠ i in l, ∃ big : 2^480493 ≤ (P i).n, IsEmpty (LiteralReduction (P i)
      (allocation (P i).n (P i).n_even big) (u i) (v i) (a i) (p i) (span i)) := by
  have rates := eventual_small hn (fractionConstant_pos C) hc linear positive probes gates spread
  have band := adaptive_schedule (b := fun i => (P i).b) hn (by norm_num : (0:ℝ) < 3/4)
    hc hC (by
      filter_upwards [linear] with i hi
      exact ⟨hi,(show (P i).b ≤ (P i).n by have := (P i).n_eq; omega).trans
        (Nat.le_mul_of_pos_left _ (by omega))⟩) (rates.mono fun _ h => h.1) width
  filter_upwards [hn.eventually (eventually_ge_atTop (2^480493)),arity,rates,band]
    with i big hu hi bounds
  obtain ⟨pb,ht,ut,vt,bt,st,scale⟩ := bounds
  refine ⟨big,⟨fun r => ?_⟩⟩
  exact (not_lt_of_ge hi.2) (literal_charge (P i) big hi.1.1 pb hu ht ut vt bt st scale r)

end Multi.OracleReplay
