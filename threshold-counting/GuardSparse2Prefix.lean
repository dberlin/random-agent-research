module

public import GuardSparse2Run

@[expose] public section

namespace ThresholdCounting.Gcost
open Finset Counted ProductPanel Guard7 ProjectionGuard ProjectionGuard.GuardPanel
open ProjectionGuard.Sparse2 ProjectionGuard.Gcost
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

variable {ι D K : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D]
    [Fintype K] [DecidableEq K] {d : ℕ} (L E : ι → D → ℚ) (θ : ι → ℚ)
    (β : K → ι → ℚ) (τ : K → ℚ) (H : SparseDiff (realRows L) (realRows E) d)
    (μ : D → Bool → ℚ)

lemma sparseChoose_spec (hw : ∀ i b, 0 ≤ μ i b) (total : ∀ i, ∑ b, μ i b = 1)
    (n : ℕ) {ξ : ℚ} (hx : 0 < ξ) (h1 : ξ ≤ 1) (s : Finset D) (x : D → Bool) :
    let v := (sparseChoose L E θ β τ H μ n hx s x).val
    (∀ o, 0 ≤ v o) ∧ (∑ o, v o = 1) ∧
      SignedLaw.Close v (GuardList.atom (GuardList.fixed μ s x) (GuardList.answer L E θ β τ))
        (3 * ξ / 4) := by
  have nn := fixed_nonneg hw s x
  have mass (i) : ∑ b, GuardList.fixed μ s x i b = 1 := by
    by_cases hi : i ∈ s
    · simp [GuardList.fixed, pinQ, hi]
    · simpa only [GuardList.fixed, pinQ, dite_eq_right hi] using total i
  simp only [sparseChoose, bind_val]
  split
  · rw [cexact_val]
    refine ⟨fun o => ?_, sum_atom_one _ mass, fun S => ?_⟩
    · exact sum_nonneg fun y _ => by
        split
        · exact prod_nonneg fun i _ => nn i _
        · exact le_rfl
    · simp only [exactLaw, sub_self, abs_zero]
      positivity
  · rw [sparseRun_val]
    have eq : realRows (L + E) = realRows L + realRows E := by
      funext i j
      simp [realRows]
    exact (explicitGuard θ H).rationalLaw_spec (L + E) β τ eq (GuardList.fixed μ s x)
      nn mass hx h1

lemma sparseChoose_sample (hw : ∀ i b, 0 ≤ μ i b) (total : ∀ i, ∑ b, μ i b = 1)
    (n : ℕ) {ε : ℚ} (he : 0 < ε) (h1 : ε ≤ 1) :
    let v := fun s x => (sparseChoose L E θ β τ H μ n
      (GuardList.accuracy_pos D (K → Bool) he) s x).val
    let xs := GuardList.sample (GuardList.labelTable K).val μ v (GuardList.length (K → Bool) ε)
    (∀ j, 0 < wordMass (A := fun _ : D => Bool) μ (xs j)) ∧
    ∀ event : (K → Bool) → Bool,
      let f := event ∘ GuardList.answer L E θ β τ
      eventFrequency (A := fun _ : D => Bool) xs f ∈ Set.Icc (0 : ℚ) 1 ∧
      |eventFrequency (A := fun _ : D => Bool) xs f -
        eventMass (A := fun _ : D => Bool) μ f| ≤ ε := by
  intro v xs
  have hx := GuardList.accuracy_pos D (K → Bool) he
  have h := sparseChoose_spec L E θ β τ H μ hw total n hx ((GuardList.accuracy_le _ _ he).trans h1)
  have good (s x o) : |v s x o - GuardList.atom (GuardList.fixed μ s x)
      (GuardList.answer L E θ β τ) o| ≤ GuardList.accuracy D (K → Bool) ε := by
    have ho := (h s x).2.2 {o}
    rw [sum_singleton, sum_singleton] at ho
    exact ho.trans (by linarith only [hx])
  have hn := GuardList.length_pos (K → Bool) he
  obtain ⟨supp, err⟩ := GuardList.sample_spec (GuardList.labelTable K).val hw total hx.le good (h ∅ (fun _ => false)).1
    (h ∅ (fun _ => false)).2.1 hn
  exact ⟨supp, fun event => ⟨eventFrequency_mem hn _ _,
    (err event).trans (GuardList.error_budget D (K → Bool) he)⟩⟩

#print axioms sparseChoose_spec
#print axioms sparseChoose_sample
end
end ThresholdCounting.Gcost
