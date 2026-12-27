module

public import Thm8_Attain
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Theorem 8: the maximum and public coins

Even though the message alphabet varies, every strategy induces a Boolean function
on the same finite input space. This also lets us fix coins on arbitrary probability
spaces, without requiring the set of coin outcomes itself to be finite.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup.ReadPrice

open Finset MeasureTheory
open scoped Classical BigOperators

noncomputable section

/-- Only the output on each pair of inputs matters for correlation. -/
theorem achievable_finite (b B t : ℕ) (r : ℝ) : (achievable b B t r).Finite := by
  let score := fun f : Table b → Tuple b B → Bool =>
    |𝔼 g, 𝔼 x, tableSign (f g x) * lookupSign g x|
  refine (Set.finite_range score).subset ?_
  rintro c ⟨n, enc, dec, -, -, rfl⟩
  exact ⟨fun g x => (dec g (enc x)).eval (bits x), rfl⟩

private theorem finite_max {S : Set ℝ} (hf : S.Finite) (hne : S.Nonempty) :
    ∃ m, IsGreatest S m := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨m, hm, hmax⟩ := exists_max_image hf.toFinset id
    ⟨x, hf.mem_toFinset.mpr hx⟩
  exact ⟨m, hf.mem_toFinset.mp hm, fun y hy => hmax y (hf.mem_toFinset.mpr hy)⟩

/-- The actual supremum is achieved, including for empty address tuples or words. -/
theorem Cstar_attained (b B t : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ (n : ℕ) (enc : Tuple b B → Fin n) (dec : Table b → Fin n → ProbeTree (Pos b B)),
      (n : ℝ) ≤ (2 : ℝ) ^ r ∧ (∀ g u, (dec g u).depth ≤ t) ∧
      corr enc dec = Cstar b B t r := by
  obtain ⟨m, hm⟩ := finite_max (achievable_finite b B t r) (achievable_nonempty b B t hr)
  rw [Cstar, hm.csSup_eq]
  exact hm.1

variable {b B t : ℕ} {r : ℝ} {Ω : Type*} [MeasurableSpace Ω]

/-- The coin law does not depend on either input. Average the signed score over
coins before taking its absolute value, allowing even the alphabet to vary by coin. -/
def publicCoinCorr (μ : Measure Ω) {n : Ω → ℕ}
    (enc : ∀ ω, Tuple b B → Fin (n ω))
    (dec : ∀ ω, Table b → Fin (n ω) → ProbeTree (Pos b B)) : ℝ :=
  |∫ ω, (𝔼 g, 𝔼 x, tableSign ((dec ω g (enc ω x)).eval (bits x)) * lookupSign g x) ∂μ|

/-- A single coin outcome does at least as well as the randomized protocol.
The message and worst-case depth bounds apply separately to every outcome. -/
theorem publicCoinCorr_fix (μ : Measure Ω) [IsProbabilityMeasure μ] {n : Ω → ℕ}
    (enc : ∀ ω, Tuple b B → Fin (n ω))
    (dec : ∀ ω, Table b → Fin (n ω) → ProbeTree (Pos b B))
    (hn : ∀ ω, (n ω : ℝ) ≤ (2 : ℝ) ^ r) (hd : ∀ ω g u, (dec ω g u).depth ≤ t) :
    ∃ ω, publicCoinCorr μ enc dec ≤ corr (enc ω) (dec ω) ∧
      corr (enc ω) (dec ω) ≤ Cstar b B t r := by
  let c := fun ω => corr (enc ω) (dec ω)
  have hsub : Set.range c ⊆ achievable b B t r := by
    rintro _ ⟨ω, rfl⟩
    exact ⟨n ω, enc ω, dec ω, hn ω, hd ω, rfl⟩
  have hfin := (achievable_finite b B t r).subset hsub
  obtain ⟨w, _⟩ := (Filter.Eventually.of_forall (f := ae μ) (fun _ => True.intro)).exists
  obtain ⟨m, ⟨ω, rfl⟩, hmax⟩ := finite_max hfin ⟨c w, Set.mem_range_self w⟩
  refine ⟨ω, ?_, le_Cstar (hsub ⟨ω, rfl⟩)⟩
  unfold publicCoinCorr
  rw [← Real.norm_eq_abs]
  have hbound : ∀ᵐ w ∂μ, ‖𝔼 g, 𝔼 x,
      tableSign ((dec w g (enc w x)).eval (bits x)) * lookupSign g x‖ ≤ c ω :=
    Filter.Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs]
      exact hmax (Set.mem_range_self w)
  simpa [c] using norm_integral_le_of_norm_le_const hbound

theorem publicCoinCorr_le_Cstar (μ : Measure Ω) [IsProbabilityMeasure μ] {n : Ω → ℕ}
    (enc : ∀ ω, Tuple b B → Fin (n ω))
    (dec : ∀ ω, Table b → Fin (n ω) → ProbeTree (Pos b B))
    (hn : ∀ ω, (n ω : ℝ) ≤ (2 : ℝ) ^ r) (hd : ∀ ω g u, (dec ω g u).depth ≤ t) :
    publicCoinCorr μ enc dec ≤ Cstar b B t r := by
  obtain ⟨_, h, h'⟩ := publicCoinCorr_fix μ enc dec hn hd
  exact h.trans h'

#print axioms achievable_finite
#print axioms Cstar_attained
#print axioms publicCoinCorr_fix
#print axioms publicCoinCorr_le_Cstar

end

end SelectiveLookup.ReadPrice
