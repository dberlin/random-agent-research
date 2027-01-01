module

public import PromiseTotalTransfer
public import WeightedAgreements
public import PackingComposition

@[expose] public section
noncomputable section
namespace PartialComposition.ParityReset
open Finset
open scoped Classical
open Weighted

open FractionalPacking
variable {I : Type} [Fintype I] {w : I → ℕ} {f : Promise (Cube I)}

/-- Agreement with the paper's intrinsic multilinear weighted optimum.
The nonempty promise here is necessary only because weightedDegrees ranges
also over negative real thresholds, and the zero function has empty support. -/
theorem minimum_price (p : ∀ i, 0 < w i) (legal : ∃ x b, f x = some b) :
    IsLeast (weightedDegrees (fun i => (w i:ℝ)) f) (price w f:ℝ) := by
  obtain ⟨x,b,hx⟩ := legal
  constructor
  · have best := (fibres_iff p f (price w f)).mp (price_eq p f).ge
    obtain ⟨q,h,u,l⟩ := best
    exact ⟨q,budget_iff.mp h,u,l⟩
  intro d hd
  have n := nonneg_price (fun i => Nat.cast_nonneg (w i)) hx hd
  obtain ⟨q,h,u,l⟩ := hd
  have test : ⌊d⌋₊ ∈ costs w f := by
    refine ⟨q,budget_iff.mpr ?_,u,l⟩
    intro S lt
    apply h
    by_contra! le
    have a : (↑(∑ i ∈ S, w i) : ℝ) ≤ d := by simpa only [Nat.cast_sum] using le
    apply lt.not_ge
    change (∑ i ∈ S, (w i:ℝ)) ≤ (⌊d⌋₊:ℝ)
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr (Nat.le_floor a)
  rw [price_eq p]
  exact (Nat.cast_le.mpr ((fibres_iff p f _).mpr test)).trans (Nat.floor_le n)

theorem repeated_minimum (p : ∀ i, 0 < w i) (M : ℕ) (f : Promise (Cube I)) :
    IsLeast (weightedDegrees (fun i => (repeatPrice M w i:ℝ)) (total M f))
      (bdeg (total M (fibres w f)):ℝ) := by
  rw [← repeated_price p]
  exact minimum_price (w:=repeatPrice M w) (fun a => p a.2)
    ⟨fun _ => true,total_defined _ _⟩

end PartialComposition.ParityReset
