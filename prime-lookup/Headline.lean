module

public import LookupStatements
public import LookupSix
public import LookupConverse
public import LookupRemarks

/-!
# Headline statements

* `lemma2`, `lemma3`, `theorem1` (`LookupStatements`), `lemma4`, `lemma5` (`LookupEntropy`),
  `theorem6` (`LookupSix`).
* Satisfiability witnesses for the hypotheses of Lemmas 4, 5 and Theorem 6: the exact
  circuit of Theorem 1 for lookup parity with upper moduli `(2, 4)` (`D = r = 1`).
-/

@[expose] public section

namespace PrimeLookup

open Finset MeasureTheory
open scoped BigOperators

/-- Lookup parity as a sign predicate on `ZMod 2`. -/
noncomputable def parityTarget : ZMod 2 → ℝ := fun z => if z = 0 then 1 else -1

theorem parityTarget_sign : ∀ z, |parityTarget z| = 1 := theorem1_parity_witness.1

/-- The exact circuit of Theorem 1 for parity with upper moduli `(2, 4)`: its layer-two gates
satisfy the hypotheses of Lemmas 4 and 5, and its uniform error is zero. -/
theorem exact_parity_circuit {b : ℕ} (hb : 0 < b) :
    ∃ V : ScheduledCircuit b 2 4 2 [1], (∀ g, LowerGate 4 (V.F g)) ∧
      (∀ w, V.out w = parityTarget (scheduledSum w)) ∧
      (𝔼 w : ScheduledInput b,
        if parityTarget (scheduledSum w) = V.out w then (0 : ℝ) else 1) = 0 := by
  obtain ⟨V, -, hv, -⟩ := scheduledExactIdentity (b := b) Nat.prime_two 4 1 [] 1 parityTarget
    parityTarget_sign hb
  refine ⟨V, fun g => (V.lower g).lowerGate le_rfl, hv, ?_⟩
  simp [hv]

/-- `D = r = 1` for upper moduli `(2, 4)`. -/
theorem parity_degree : lookupDegree 2 [1] (2 - 1) ≤ 1 ∧ lookupExponent 2 [1] 1 = 1 := by
  decide

/-- Lemma 4 applies to the witness circuit (its hypotheses are satisfiable). -/
example {b : ℕ} (hb : 0 < b) : ∃ V : ScheduledCircuit b 2 4 2 [1],
    (∑ i, (𝔼 x, (liveCount (fun j => (V.W j).live) i x : ℝ) ^ 1) ^ (1 / ((1 : ℕ) : ℝ)) ≤
      lookupK 1 * Fintype.card (Σ g, V.J g)) := by
  obtain ⟨V, hF, -, -⟩ := exact_parity_circuit hb
  exact ⟨V, (lemma4 Nat.prime_two le_rfl parity_degree.1 V.W V.F hF V.test V.wt V.S V.offset
    V.f V.upper).1⟩

/-- Lemma 5 applies to the witness circuit at `δ = 1/2`, `t = 1`. -/
example {b : ℕ} (hb : 0 < b) : ∃ V : ScheduledCircuit b 2 4 2 [1],
    2 * (1 / 2 : ℝ) ≤ ‖lookupStep^[1] parityTarget‖ +
      (∑ j ∈ range 1, ‖lookupGradient (lookupStep^[j] parityTarget)‖) *
        Real.sqrt (2 * Real.log 2 / (2 : ℝ) ^ b * (1 + lookupA 2 2 + lookupC 2 2 4 *
          (lookupK 1 * Fintype.card (Σ g, V.J g) /
            (↑(Fintype.card (Fin (lookupBlocks b)) - 1 + 1) : ℝ)) ^ 1)) := by
  obtain ⟨V, hF, -, herr⟩ := exact_parity_circuit hb
  refine ⟨V, lemma5 (t := 1) Nat.prime_two le_rfl parity_degree.1
    (by rw [Fintype.card_fin]; exact lookupBlocks_pos b) V.W V.F hF V.test V.sign V.wt V.S
    V.offset V.f V.upper parityTarget parityTarget_sign ?_⟩
  have h : (𝔼 w : ScheduledInput b,
      if parityTarget (scheduledSum w) = V.out w then (0 : ℝ) else 1) ≤ 1 / 2 - 1 / 2 := by
    rw [herr]; norm_num
  exact h

/-- A sign function taking both values has mean of absolute value below one. -/
theorem abs_expect_lt_one {Ω : Type*} [Fintype Ω] (F : Ω → ℝ) (hF : ∀ x, |F x| ≤ 1)
    {x₀ x₁ : Ω} (h0 : F x₀ = 1) (h1 : F x₁ = -1) : |𝔼 x, F x| < 1 := by
  rw [abs_lt]
  constructor
  · calc (-1 : ℝ) = 𝔼 _x : Ω, (-1 : ℝ) := by
          have : Nonempty Ω := ⟨x₀⟩
          exact (Fintype.expect_const _).symm
      _ < 𝔼 x, F x := Finset.expect_lt_expect (fun x _ => (abs_le.mp (hF x)).1)
          ⟨x₀, mem_univ _, by rw [h0]; norm_num⟩
  · calc (𝔼 x, F x) < 𝔼 _x : Ω, (1 : ℝ) := Finset.expect_lt_expect
          (fun x _ => (abs_le.mp (hF x)).2) ⟨x₁, mem_univ _, by rw [h1]; norm_num⟩
      _ = 1 := by
          have : Nonempty Ω := ⟨x₀⟩
          exact Fintype.expect_const _

/-- The hypotheses of both parts of Theorem 6 are satisfiable for every `b ≥ 1`: the exact
parity circuit has `δ = 1/2` and `Γ = 1 - |ν| > 0`, and as a (deterministic) randomized
circuit it has measurable error events of measure `0 ≤ 1/2 - 1/2`. -/
theorem theorem6_witness {b : ℕ} (hb : 0 < b) :
    ∃ V : ScheduledCircuit b 2 4 2 [1],
      (𝔼 w : ScheduledInput b,
        if parityTarget (scheduledSum w) = V.out w then (0 : ℝ) else 1) ≤ 1 / 2 - 1 / 2 ∧
      0 < 2 * (1 / 2 : ℝ) - |𝔼 w : ScheduledInput b, parityTarget (scheduledSum w)| ∧
      (∃ x y, parityTarget x ≠ parityTarget y) ∧
      (∀ w, MeasurableSet {_i : Unit | V.out w ≠ parityTarget (scheduledSum w)}) ∧
      (∀ w, (Measure.dirac ()).real
        {_i : Unit | V.out w ≠ parityTarget (scheduledSum w)} ≤ 1 / 2 - 1 / 2) := by
  obtain ⟨V, -, hv, herr⟩ := exact_parity_circuit hb
  refine ⟨V, by rw [herr]; norm_num, ?_, theorem1_parity_witness.2.1,
    fun w => MeasurableSet.of_discrete, fun w => ?_⟩
  · let w₀ : ScheduledInput b := (fun _ => false, fun _ _ => false)
    let w₁ : ScheduledInput b := (fun _ => true, fun _ _ => false)
    have h0 : parityTarget (scheduledSum w₀) = 1 := by simp [parityTarget, scheduledSum, w₀]
    have hodd : ((lookupBlocks b : ℕ) : ZMod 2) = 1 := by
      unfold lookupBlocks
      push_cast
      rw [show (2 : ZMod 2) = 0 from rfl]
      simp
    have h1 : parityTarget (scheduledSum w₁) = -1 := by
      simp [parityTarget, scheduledSum, w₁, hodd]
    have := abs_expect_lt_one (fun w : ScheduledInput b => parityTarget (scheduledSum w))
      (fun w => (parityTarget_sign _).le) h0 h1
    linarith
  · have : {_i : Unit | V.out w ≠ parityTarget (scheduledSum w)} = ∅ := by
      ext i; simp [hv]
    rw [this]
    simp

/-! ## Headline theorems -/

/-- The worked examples after Theorem 1 (moduli listed from layer 3 to the output):
`(2,2) ↦ D = 0`, `(2,4) ↦ 1`, `(4,2) ↦ 2`, `(3,3,3) ↦ 3`, `(4,4) ↦ 4`. -/
theorem degree_examples :
    lookupDegree 2 [1] 0 = 0 ∧ lookupDegree 2 [1] 1 = 1 ∧ lookupDegree 2 [2] 0 = 2 ∧
      lookupDegree 3 [1, 1] 0 = 3 ∧ lookupDegree 2 [2] 1 = 4 := by
  decide

#check @lemma2
#check @lemma3
#check @lemma4
#check @lemma5
#check @theorem1
#check @theorem6

#check @eta_lower_bound
#check @converse_profile
#check @gibbs_row
#check @parity_rowEntropy
#check @parity_lower
#check @parity_lower_D0
#check @parity_lower_delta
#check @transition_rowEntropy
#check @altSign_transition_tendsto
#check @altSign_mean

#print axioms lemma2
#print axioms lemma3
#print axioms lemma4
#print axioms lemma5
#print axioms theorem1
#print axioms theorem6
#print axioms theorem1_parity_witness
#print axioms exact_parity_circuit
#print axioms theorem6_witness
#print axioms eta_lower_bound
#print axioms converse_profile
#print axioms gibbs_row
#print axioms parity_rowEntropy
#print axioms parity_lower
#print axioms parity_lower_D0
#print axioms parity_lower_delta
#print axioms transition_rowEntropy
#print axioms altSign_transition_tendsto
#print axioms altSign_mean
#print axioms degree_examples

end PrimeLookup
