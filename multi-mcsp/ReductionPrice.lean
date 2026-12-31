module
public import ReductionRows

@[expose] public section
noncomputable section
namespace Multi.ReductionRows
open Classical Filter Multi.TwistedLadder Multi.ParityEdges Multi.DepthLadder
open Multi.LadderRounding

/-- At least half the even ladders have *both* scalar cost and decoded
budget strictly above the rounded absolute cutoff. In particular a rejected
table anywhere in the reduction domain must exceed that price, up to the
budget spread. The rejected table need not itself arise on a ladder. -/
theorem deterministic {ι : Type*} {l : Filter ι} (P : ι → Params)
    {u v p : ι → ℕ} {C : ℕ} {ε c : ℝ} (hn : Tendsto (fun i => (P i).n) l atTop)
    (hε : 0 < ε) (hc : 0 < c) (hC : 2 ≤ C)
    (linear : ∀ᶠ i in l, c * ((P i).n:ℝ) ≤ (P i).b)
    (queries : ∀ᶠ i in l, 1 ≤ p i ∧ (p i:ℝ) ≤ ((P i).n:ℝ)^(1-ε))
    (width : ∀ᶠ i in l, (u i:ℝ) ≤ C * Real.logb 2 (P i).n ∧ (v i:ℝ) ≤ C * Real.logb 2 (P i).n)
    (out : ∀ i, Cube (P i).b → Answer (u i) (v i)) (decode : ∀ i, (Fin (v i) → Bool) → ℕ)
    (rows : ∀ᶠ i in l, Adaptive (out i) (p i)) (correct : ∀ᶠ i in l, Exact (P i) (out i) (decode i)) :
    ∀ᶠ i in l,
      let s := LadderRounding.cutoff (1/1536) (P i).b (p i) (P i).n
      1/2 ≤ prob false (expensive (out i) (decode i) s) ∧
      ∀ (T : Table (Fin (u i-1))) (B span price : ℕ),
        (∀ x, decode i (out i x).2 ≤ B + span) → ¬Fits {T} B → Fits {T} price →
        s + 1 < price + span := by
  have mass := universal_fraction P hn hε hc hC linear queries width out decode
    (rows.mono fun _ h => h.ordered) (correct.mono fun _ h => h.parity_test)
  filter_upwards [mass] with i bound
  exact ⟨bound,fun T _ _ _ range reject realized =>
    rejected_above (out i) (decode i) (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) bound)
      range T reject realized⟩

end Multi.ReductionRows
