module

public import Circuit

/-! Actual success probabilities, uniform input agreement, and arbitrary coin laws. -/

@[expose] public section
namespace SelectiveLookup.Wire
open Finset MeasureTheory
open scoped Classical BigOperators
noncomputable section

variable {X : Type} [Fintype X] {Ω : Type*}

/-- The uniform fraction of inputs for which the predicted sign equals the target. -/
def agreement (target : X → ℝ) (predict : X → Bool) : ℝ :=
  𝔼 x, if tableSign (predict x) = target x then (1 : ℝ) else 0

/-- Signed prediction advantage before taking absolute values. -/
theorem agreement_identity [Nonempty X] (target : X → ℝ) (ht : ∀ x, |target x| = 1)
    (predict : X → Bool) :
    (𝔼 x, tableSign (predict x) * target x) = 2 * agreement target predict - 1 := by
  have point (x : X) : tableSign (predict x) * target x =
      2 * (if tableSign (predict x) = target x then (1 : ℝ) else 0) - 1 := by
    rcases (abs_eq zero_le_one).mp (ht x) with h | h <;>
      cases predict x <;> norm_num [tableSign,h]
  simp_rw [point]
  rw [expect_sub_distrib, ← mul_expect, expect_const univ_nonempty]
  rfl

theorem correlation_eq [Nonempty X] (target : X → ℝ) (ht : ∀ x, |target x| = 1)
    (predict : X → Bool) :
    |𝔼 x, tableSign (predict x) * target x| = 2 * |agreement target predict - 1 / 2| := by
  rw [agreement_identity target ht predict,
    show 2 * agreement target predict - 1 = 2 * (agreement target predict - 1 / 2) by ring,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

def success (target : X → ℝ) (predict : Ω → X → Bool) (x : X) : Set Ω :=
  {ω | tableSign (predict ω x) = target x}

variable [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Exchange the finite uniform input average with an arbitrary probability law
on coin fixings. Only the correctness events need to be measurable. -/
theorem average_coins (target : X → ℝ) (predict : Ω → X → Bool)
    (hm : ∀ x, MeasurableSet (success target predict x)) :
    Integrable (fun ω => agreement target (predict ω)) μ ∧
    (∫ ω, agreement target (predict ω) ∂μ) = 𝔼 x, μ.real (success target predict x) := by
  let f (x : X) := (success target predict x).indicator (fun _ => (1 : ℝ))
  have hi (x : X) : Integrable (f x) μ := (integrable_const _).indicator (hm x)
  have he (ω : Ω) : agreement target (predict ω) = (∑ x, f x ω) / Fintype.card X := by
    rw [agreement, Fintype.expect_eq_sum_div_card]
    simp only [f, Set.indicator, success, Set.mem_ofPred_eq]
  have hf (x : X) : (∫ ω, f x ω ∂μ) = μ.real (success target predict x) :=
    integral_indicator_one (hm x)
  simp_rw [he]
  constructor
  · exact (integrable_finsetSum univ (fun x _ => hi x)).div_const _
  · rw [integral_div, integral_finsetSum univ (fun x _ => hi x), Fintype.expect_eq_sum_div_card]
    simp only [hf]

/-- The chosen fixing retains the common budget, for any predicate on fixings.
There is no expectation of a resource cost in this statement. -/
theorem fix_coins (target : X → ℝ) (predict : Ω → X → Bool)
    (hm : ∀ x, MeasurableSet (success target predict x)) (budget : Ω → Prop)
    (common : ∀ ω, budget ω) :
    ∃ ω, budget ω ∧ (𝔼 x, μ.real (success target predict x)) ≤ agreement target (predict ω) := by
  obtain ⟨hi,he⟩ := average_coins μ target predict hm
  obtain ⟨ω,hω⟩ := exists_integral_le hi
  exact ⟨ω, common ω, he.symm.le.trans hω⟩

theorem fix_coins_pointwise [Nonempty X] (target : X → ℝ) (predict : Ω → X → Bool)
    (hm : ∀ x, MeasurableSet (success target predict x)) (budget : Ω → Prop)
    (common : ∀ ω, budget ω) (p : ℝ) (hp : ∀ x, p ≤ μ.real (success target predict x)) :
    ∃ ω, budget ω ∧ p ≤ agreement target (predict ω) := by
  obtain ⟨ω,hω,h⟩ := fix_coins μ target predict hm budget common
  exact ⟨ω, hω, (le_expect univ_nonempty fun x _ => hp x).trans h⟩

end
end SelectiveLookup.Wire

#check SelectiveLookup.Wire.correlation_eq
#check SelectiveLookup.Wire.average_coins
#check SelectiveLookup.Wire.fix_coins
#check SelectiveLookup.Wire.fix_coins_pointwise
#print axioms SelectiveLookup.Wire.correlation_eq
#print axioms SelectiveLookup.Wire.average_coins
#print axioms SelectiveLookup.Wire.fix_coins
#print axioms SelectiveLookup.Wire.fix_coins_pointwise
