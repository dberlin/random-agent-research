module
public import DepthEntries
public import DepthSaving
public import DepthCoins

@[expose] public section
noncomputable section
namespace Multi.ReductionRows
open Classical Finset Filter Multi.TwistedLadder Multi.ParityEdges Multi.DepthLadder
open Multi.LadderConsequences

/-- A common saving for both implications, independent of the ladder
sequence, its linearity constant, the individual maps and the seed laws.
The only outside input is the single-formula decision-tree bound. -/
theorem depth_outcomes {C d : ℕ} {c : ℝ} (hC : 2 ≤ C) (hd : 1 ≤ d) (hc : 0 < c)
    (leaf : Saving d c) {ι : Type*} {l : Filter ι} {Ω : ι → Type*} :
    ∃ a : ℝ, 0 < a ∧ ∀ (P : ι → Params) (u v w : ι → ℕ) (ρ : ℝ),
      Tendsto (fun i => (P i).n) l atTop → 0 < ρ →
      (∀ᶠ i in l, ρ * ((P i).n:ℝ) ≤ (P i).b) →
      (∀ᶠ i in l, 1 ≤ u i) →
      (∀ᶠ i in l, (u i:ℝ) ≤ C * Real.logb 2 (P i).n ∧
        (v i:ℝ) ≤ C * Real.logb 2 (P i).n ∧ w i ≤ (P i).n^C) →
      ∀ decode : ∀ i, (Fin (v i) → Bool) → ℕ,
      (∀ out : ∀ i, Cube (P i).b → Answer (u i) (v i),
        (∀ᶠ i in l, Entries (P i) (out i) (w i) d) →
        (∀ᶠ i in l, Exact (P i) (out i) (decode i)) →
        ∀ᶠ i in l, ∀ side : Bool,
          let L := Real.logb 2 (P i).n
          let s := ⌊a * ((P i).b:ℝ) / L^(d+1)⌋₊
          prob side (univ.filter fun x => Fits {(out i x).1} s ∨ decode i (out i x).2 ≤ s) ≤
            1 / (2:ℝ)^(a * ((P i).b:ℝ) / L^d)) ∧
      (∀ (seeds : ∀ i, Finset (Ω i)) (weight : ∀ i, Ω i → ℝ),
        (∀ i, ∀ z ∈ seeds i, 0 ≤ weight i z) → (∀ i, ∑ z ∈ seeds i, weight i z = 1) →
        ∀ out : ∀ i, Ω i → Cube (P i).b → Answer (u i) (v i),
        (∀ᶠ i in l, ∀ z ∈ seeds i, Entries (P i) (out i z) (w i) d) →
        (∀ᶠ i in l, ∀ z ∈ seeds i, ∀ x, (decode i (out i z x).2:ℝ) ≤
          a * ((P i).b:ℝ) / (Real.logb 2 (P i).n)^(d+1)) →
        ∀ᶠ i in l, (∑ z ∈ seeds i, weight i z * switchSuccessProb (univ.filter fun x =>
          Fits {(out i z x).1} (decode i (out i z x).2))) ≤
          1/2 + (1 / (2:ℝ)^(a * ((P i).b:ℝ) / (Real.logb 2 (P i).n)^d)) / 2) := by
  obtain ⟨R,bound⟩ := leaf.decay hd hc
  refine ⟨rate C R d,rate_pos C d bound.2.1,?_⟩
  intro P u v w ρ growth pos linear arity width decode
  constructor
  · intro out bits correct
    refine eventual_depth_tails bound P growth pos hC linear width out decode ?_
      (correct.mono fun _ h => h.parity_test)
    filter_upwards [arity,bits] with i hu gate
    exact ⟨hu,gate.bit hu⟩
  · intro seeds weight nn norm out bits low
    refine eventual_depth_advantage bound P growth pos hC linear width seeds weight nn norm out decode ?_ low
    filter_upwards [arity,bits] with i hu gate
    exact ⟨hu,fun z hz => (gate z hz).bit hu⟩

end Multi.ReductionRows
