module

public import Guard7Families

@[expose] public section

/-!
# The exact branch

When `2^d > N` the paper computes the conditional laws exactly by enumerating
the at most `2^v` words instead of calling Theorem 1. The resulting estimator
is exact, hence valid at every tolerance, and the same list constructions
apply to it: the single-family list of Theorem 7 and the common list for `H`
families.
-/

namespace ThresholdCounting.Guard7
open Finset
open ThresholdCounting.ProjectionGuard ThresholdCounting.ProjectionGuard.GuardPanel
open ThresholdCounting.ProjectionGuard.GuardList
noncomputable section

variable {D Ω : Type} [DecidableEq D] [Fintype D] [DecidableEq Ω] [Fintype Ω]

omit [Fintype D] in
theorem fixed_empty' (μ : D → Bool → ℚ) (x : D → Bool) : fixed μ ∅ x = μ := by
  funext i b
  simp [fixed, pinQ]

theorem sum_atom_one (out : (D → Bool) → Ω) {ν : D → Bool → ℚ}
    (total : ∀ i, ∑ b, ν i b = 1) : ∑ o, atom ν out o = 1 := by
  unfold atom
  rw [sum_comm]
  refine (sum_congr rfl (g := wordMass (A := fun _ : D => Bool) ν) fun x _ => ?_).trans ?_
  · rw [sum_ite_eq]
    simp
  · unfold wordMass
    rw [← Fintype.prod_sum]
    exact prod_eq_one fun i _ => total i

variable (out : (D → Bool) → Ω) (μ : D → Bool → ℚ)

/-- The conditional answer law computed exactly, by enumerating the cube. -/
def exactLaw : Finset D → (D → Bool) → Ω → ℚ := fun s x o => atom (fixed μ s x) out o

variable [Nonempty Ω]

/-- The list built from exact conditional laws. No approximation is used, so
only the rounding of the label draws contributes to the error. -/
theorem enum_list (roster : Roster Ω) (hw : ∀ i b, 0 ≤ μ i b) (total : ∀ i, ∑ b, μ i b = 1)
    {ε : ℚ} (he : 0 < ε) :
    let xs := GuardList.sample roster μ (exactLaw out μ) (GuardList.length Ω ε)
    (∀ j, 0 < wordMass (A := fun _ : D => Bool) μ (xs j)) ∧
    ∀ event : Ω → Bool,
      |eventFrequency (A := fun _ : D => Bool) xs (event ∘ out) -
        eventMass (A := fun _ : D => Bool) μ (event ∘ out)| ≤ ε := by
  intro xs
  have hδ : 0 < GuardList.accuracy D Ω ε := GuardList.accuracy_pos D Ω he
  have good : ∀ s x o, |exactLaw out μ s x o - atom (fixed μ s x) out o| ≤ GuardList.accuracy D Ω ε := by
    intro s x o
    simp [exactLaw, hδ.le]
  have nn : ∀ o, 0 ≤ exactLaw out μ ∅ (fun _ => false) o := by
    intro o
    refine sum_nonneg fun x _ => ?_
    split
    · exact prod_nonneg fun i _ => by
        rw [fixed_empty']
        exact hw i _
    · exact le_rfl
  have one : ∑ o, exactLaw out μ ∅ (fun _ => false) o = 1 := by
    simp only [exactLaw, fixed_empty']
    exact sum_atom_one out total
  obtain ⟨supp, err⟩ := GuardList.sample_spec (out := out) roster hw total hδ.le good nn one (GuardList.length_pos Ω he)
  exact ⟨supp, fun event => (err event).trans (GuardList.error_budget D Ω he)⟩

omit [Fintype D] in
theorem fixed_nonneg {μ : D → Bool → ℚ} (hw : ∀ i b, 0 ≤ μ i b) (s : Finset D) (x : D → Bool)
    (i : D) (b : Bool) : 0 ≤ fixed μ s x i b := by
  by_cases hi : i ∈ s
  · simp only [fixed, pinQ, dite_eq_left hi]
    split <;> simp
  · simpa only [fixed, pinQ, dite_eq_right hi] using hw i b

section Families
variable {F : Type} [Fintype F] (outs : F → (D → Bool) → Ω) (μ : D → Bool → ℚ)

/-- One exact estimator for all the families. -/
def famExactEst : Families.Estimator D (fun _ : D => Bool) (fun _ : F => Ω) :=
  fun s x f => exactLaw (outs f) μ s x

omit [Fintype Ω] [Nonempty Ω] [Fintype F] in
theorem famExactEst_valid (hw : ∀ i b, 0 ≤ μ i b) {ξ : ℚ} (hξ : 0 ≤ ξ) :
    Families.Valid (A := fun _ : D => Bool) μ outs (famExactEst outs μ) ξ := by
  intro s x _
  refine ⟨fun f o => sum_nonneg fun y _ => ?_, fun f S => ?_⟩
  · split
    · exact prod_nonneg fun i _ => fixed_nonneg hw s x i _
    · exact le_rfl
  · have hatom : ∑ a ∈ S, atom (fixed μ s x) (outs f) a =
        eventMass (A := fun _ : D => Bool) (Families.pin (A := fun _ : D => Bool) μ s x)
          (fun y => decide (outs f y ∈ S)) := by
      rw [← fixed_eq_pin μ s x]
      exact Families.atom_sum (A := fun _ : D => Bool) _ _ S
    simp only [famExactEst, exactLaw]
    rw [hatom, sub_self, abs_zero]
    exact hξ

omit [Nonempty Ω] in
/-- The common list for `H` families, with exact conditional laws. -/
theorem families_enum_list (hw : ∀ i b, 0 ≤ μ i b) (total : ∀ i, ∑ b, μ i b = 1)
    {ε : ℚ} (he : 0 < ε) {Kb : ℕ} (hK : Fintype.card Ω ≤ Kb) :
    let xs := Families.list (A := fun _ : D => Bool) μ (fun _ => letters) (panelOrder D)
      outs (famExactEst outs μ) (Families.rate ε)
      (Families.listLength Kb (Fintype.card F) ε)
    (∀ j, 0 < wordMass (A := fun _ : D => Bool) μ (xs j)) ∧
      ∀ (f : F) (event : Ω → Bool),
        |eventFrequency (A := fun _ : D => Bool) xs (event ∘ outs f) -
          eventMass (A := fun _ : D => Bool) μ (event ∘ outs f)| ≤ ε :=
  Families.list_spec (A := fun _ : D => Bool) hw total (panelOrder D) he (fun _ => hK)
    (famExactEst_valid outs μ hw (by unfold Families.tolerance; positivity))

end Families

end
end ThresholdCounting.Guard7
