module

public import PromiseAdaptiveProfile

@[expose] public section
noncomputable section
namespace PartialComposition.Adaptive
open Finset
open scoped Classical

open Weighted ProductLaw FractionalPacking ParityReset
open WeightedRounding (tensor)
variable {I : Type} [Fintype I] {w : I → ℕ} {D j : ℕ} {p : Cube I → ℝ}


variable {J : I → Type} [∀ i, Fintype (J i)] {g : ∀ i, Promise (Cube (J i))}
    {f : Promise (Cube I)} {δ : ℕ → ℝ}
variable {H : ℝ} {h : ℕ → ℝ}


/-- The support-sensitive adaptive bound on a chosen polynomial,
including the case of a constant or empty outer promise. -/
theorem support_bound (a : Witness (actual g) f D p) (all : Defined g)
    (both : ∀ i, Unbounded.Nonconstant (g i)) (choices : Admissible (actual g) p δ)
    (r : Ratios (actual g) (precisions g δ) p H h) :
    (degree (blocks J) (composition f g):ℝ) ≤
      267*(H*D) + 192*∑ j ∈ bands (actual g) p, correction (actual g) p δ h j := by
  have hw : ∀ i, 0 < actual g i := fun i => Unbounded.bdeg_pos (both i)
  have bound := (adaptive_bill a all choices).2
  have cost := bill_profile hw a.budget r δ
  have cap : (degree (blocks J) (composition f g):ℝ) ≤ 3*(bill D (actual g) p δ (precisions g δ):ℝ) :=
    by exact_mod_cast bound
  linarith only [cap,cost]

theorem profile_bound (a : Witness (actual g) f D p) (all : Defined g)
    (both : ∀ i, Unbounded.Nonconstant (g i)) (choices : Admissible (actual g) p δ)
    (r : Ratios (actual g) (precisions g δ) p H h) :
    (degree (blocks J) (composition f g):ℝ) ≤
      D*(267*H + 192*∑ j ∈ bands (actual g) p, h j*√(δ j)) := by
  have hw : ∀ i, 0 < actual g i := fun i => Unbounded.bdeg_pos (both i)
  linarith only [support_bound a all both choices r,correction_le hw a.budget r δ]

/-- The outer optimum is fixed *before* the precision vector is chosen.
All the sets and maxima are computed from its nonzero multilinear support. -/
theorem adaptive_forward (f : Promise (Cube I)) (g : ∀ i, Promise (Cube (J i))) (all : Defined g)
    (both : ∀ i, Unbounded.Nonconstant (g i)) :
    wildcard f g = composition f g ∧ ∃ p, Witness (actual g) f (price (actual g) f) p ∧
    ∀ δ : ℕ → ℝ, Admissible (actual g) p δ →
      let b := precisions g δ
      let H := height (actual g) b p
      let r := ratio (actual g) b p
      (degree (blocks J) (composition f g):ℝ) ≤
        267*(H*price (actual g) f) + 192*∑ j ∈ bands (actual g) p, correction (actual g) p δ r j ∧
      (degree (blocks J) (composition f g):ℝ) ≤
        price (actual g) f * (267*H + 192*∑ j ∈ bands (actual g) p, r j*√(δ j)) := by
  have hw : ∀ i, 0 < actual g i := fun i => Unbounded.bdeg_pos (both i)
  obtain ⟨p,a⟩ := cheapest f (actual g) hw
  refine ⟨forced f g all,p,a,fun δ hδ => ?_⟩
  have r := exact_ratios hw p (precisions g δ)
  exact ⟨support_bound a all both hδ r,profile_bound a all both hδ r⟩

end PartialComposition.Adaptive
