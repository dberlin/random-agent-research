module

public import PromiseAdaptiveAccuracy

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


/-- One ratio bound for the active wires at any shared precision budget.
This is the interface used by independent better-than-walk profiles. -/
lemma common_ratio (a : Witness (actual g) f D p) (all : Defined g)
    (both : ∀ i, Unbounded.Nonconstant (g i)) (choices : Admissible (actual g) p δ)
    (hn : 0 ≤ H) (high : ∀ i ∈ used p, (precisions g δ i:ℝ) ≤ H*actual g i)
    (small : ∑ j ∈ bands (actual g) p, √(δ j) ≤ 1/8) :
    (degree (blocks J) (composition f g):ℝ) ≤ 291*H*D := by
  have r : Ratios (actual g) (precisions g δ) p H (fun _ => H) :=
    ⟨hn,fun _ _ => ⟨hn,le_rfl⟩,high⟩
  have z := profile_bound a all both choices r
  rw [← mul_sum] at z
  apply z.trans
  have fee := mul_le_mul_of_nonneg_left small hn
  rw [mul_comm (291*H)]
  exact mul_le_mul_of_nonneg_left (by linarith only [fee]) (Nat.cast_nonneg _)

theorem common_target (a : Witness (actual g) f D p) (all : Defined g)
    (both : ∀ i, Unbounded.Nonconstant (g i)) (hn : 0 ≤ H)
    (high : ∀ i ∈ used p,
      (SmallError.cost (ordinary (J i)) (g i) (target (bands (actual g) p).card):ℝ) ≤ H*actual g i) :
    (degree (blocks J) (composition f g):ℝ) ≤ 291*H*D := by
  apply common_ratio (δ:=fun _ => target (bands (actual g) p).card) a all both
    (fun _ _ => target_range _) hn high
  rw [sum_const,nsmul_eq_mul]
  exact target_total _

/-- J counts only occupied bins touched by a nonzero monomial of the
chosen weighted approximant. No extraneous dependence on physical arity. -/
theorem logarithmic (a : Witness (actual g) f D p) (all : Defined g)
    (both : ∀ i, Unbounded.Nonconstant (g i)) :
    degree (blocks J) (composition f g) ≤
      291*WeightedRounding.speed*(4 + Nat.log 2 (bands (actual g) p).card)*D := by
  let m := (bands (actual g) p).card
  have h (i : I) (_ : i ∈ used p) :
      (SmallError.cost (ordinary (J i)) (g i) (target m):ℝ) ≤ (times m:ℝ)*actual g i := by
    unfold actual
    exact_mod_cast amplified (g i) m
  have e := common_target a all both (Nat.cast_nonneg (α:=ℝ) (times m)) h
  rw [Nat.mul_assoc 291 WeightedRounding.speed]
  change _ ≤ 291*times m*D
  exact_mod_cast e

theorem logarithmic_optimal (f : Promise (Cube I)) (g : ∀ i, Promise (Cube (J i)))
    (all : Defined g) (both : ∀ i, Unbounded.Nonconstant (g i)) :
    ∃ p, Witness (actual g) f (price (actual g) f) p ∧
      degree (blocks J) (composition f g) ≤
        291*WeightedRounding.speed*(4+Nat.log 2 (bands (actual g) p).card)*price (actual g) f := by
  obtain ⟨p,a⟩ := cheapest f (actual g) (fun i => Unbounded.bdeg_pos (both i))
  exact ⟨p,a,logarithmic a all both⟩

end PartialComposition.Adaptive
