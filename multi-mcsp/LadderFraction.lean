module

public import LadderMass
public import LadderScale

@[expose] public section
noncomputable section
namespace Multi.LadderRounding
open Classical Finset Filter Multi.ParityEdges Multi.QueryTail Multi.LadderConsequences
open Multi.DepthLadder Multi.TwistedLadder
open Multi.UnorderedGraphTest (fits_mono)

variable {ι : Type*} {l : Filter ι} {n b p u v : ι → ℕ} {C : ℕ} {ε c : ℝ}

/-- Theorem 12, deterministic adaptive consequence. At least half of the
    even strings eventually have both cost and budget strictly above the
    floor of b/(512(C+1)p log₂ n). The decoder may also be constant, with
    no budget rows. No a priori budget bound is assumed. -/
theorem positive_fraction (hn : Tendsto n l atTop) (hε : 0 < ε) (hc : 0 < c) (hC : 2 ≤ C)
    (linear : ∀ᶠ i in l, c * (n i:ℝ) ≤ b i ∧ b i ≤ C * n i)
    (queries : ∀ᶠ i in l, 1 ≤ p i ∧ (p i:ℝ) ≤ (n i:ℝ)^(1-ε))
    (width : ∀ᶠ i in l, (u i:ℝ) ≤ C * Real.logb 2 (n i) ∧ (v i:ℝ) ≤ C * Real.logb 2 (n i))
    (out : ∀ i, Cube (b i) → Answer (u i) (v i)) (decode : ∀ i, (Fin (v i) → Bool) → ℕ)
    (trees : ∀ᶠ i in l, ∃ (hu : 1 ≤ u i) (ts : List (QueryTree (b i) (p i))), ∀ x,
      ts.map (fun q => evalTree q x) = encodeScalarOutput hu (v i) (out i x))
    (correct : ∀ᶠ i in l, ∀ x, Fits {(out i x).1} (decode i (out i x).2) ↔ parity x = false) :
    ∀ᶠ i in l, 1/2 ≤ prob false (expensive (out i) (decode i)
      (cutoff (fractionConstant C) (b i) (p i) (n i))) := by
  filter_upwards [adaptive_schedule hn hε hc hC linear queries width, queries, trees, correct]
    with i band pi ti ci
  obtain ⟨pb,ht,ut,vt,bt,st,scale⟩ := band
  obtain ⟨hu,ts,eq⟩ := ti
  exact positive_band pi.1 pb hu (out i) (decode i) ts eq ci ht ut vt bt st scale

/-- The same bound for adaptive edge probes on the actual twisted ladders.
    The gate inputs at successive queries may depend on previous answers. -/
theorem ladder_positive_fraction (P : ι → Params) (hn : Tendsto (fun i => (P i).n) l atTop)
    (hε : 0 < ε) (hc : 0 < c) (hC : 2 ≤ C)
    (linear : ∀ᶠ i in l, c * ((P i).n:ℝ) ≤ (P i).b)
    (queries : ∀ᶠ i in l, 1 ≤ p i ∧ (p i:ℝ) ≤ ((P i).n:ℝ)^(1-ε))
    (width : ∀ᶠ i in l, (u i:ℝ) ≤ C * Real.logb 2 (P i).n ∧ (v i:ℝ) ≤ C * Real.logb 2 (P i).n)
    (out : ∀ i, Cube (P i).b → Answer (u i) (v i)) (decode : ∀ i, (Fin (v i) → Bool) → ℕ)
    (trees : ∀ᶠ i in l, ∃ (hu : 1 ≤ u i) (ts : List (EdgeORTree (P i) (p i))), ∀ x,
      ts.map (fun q => evalEdgeORTree (P i) q x) = encodeScalarOutput hu (v i) (out i x))
    (correct : ∀ᶠ i in l, ∀ x, Fits {(out i x).1} (decode i (out i x).2) ↔ parity x = false) :
    ∀ᶠ i in l, 1/2 ≤ prob false (expensive (out i) (decode i)
      (cutoff (fractionConstant C) (P i).b (p i) (P i).n)) := by
  refine positive_fraction (b := fun i => (P i).b) hn hε hc hC ?_ queries width out decode ?_ correct
  · filter_upwards [linear] with i hi
    exact ⟨hi, (show (P i).b ≤ (P i).n by have := (P i).n_eq; omega).trans
      (Nat.le_mul_of_pos_left _ (by omega))⟩
  · filter_upwards [trees] with i hi
    obtain ⟨hu,ts,eq⟩ := hi
    refine ⟨hu,ts.map (compileEdgeORTree (P i)),fun x => ?_⟩
    simpa only [List.map_map, Function.comp_def, evalTree_compileEdgeORTree] using eq x

/-- The rejection argument also applies to a domain point outside the ladder
    family. For a common budget take span = 0. -/
theorem rejected_above {b u v s : ℕ} (out : Cube b → Answer u v) (decode : (Fin v → Bool) → ℕ)
    (mass : 0 < prob false (expensive out decode s)) {B span price : ℕ}
    (range : ∀ x, decode (out x).2 ≤ B + span)
    {α : Type} (T : Table α) (reject : ¬ Fits {T} B) (realized : Fits {T} price) :
    s + 1 < price + span := by
  have ne : (side b false ∩ expensive out decode s).Nonempty := by
    by_contra h
    rw [prob, not_nonempty_iff_eq_empty.mp h, card_empty, Nat.cast_zero, zero_div] at mass
    exact lt_irrefl _ mass
  obtain ⟨x,hx⟩ := ne
  have low := (mem_filter.mp (mem_inter.mp hx).2).2.2
  have high := range x
  have hb : B < price := lt_of_not_ge fun h => reject (fits_mono realized h)
  omega

end Multi.LadderRounding
