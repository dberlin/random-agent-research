module

public import Guard7List
public import FamiliesList

@[expose] public section

/-!
# Theorem 7 for several families

The guard estimator supplies exactly the conditional answer laws that
Theorem 5 asks of an estimator, at every supported prefix and for every
family at once. One common list of the length of Theorem 5 therefore serves
`H` families with common bounds, each family's answer law being within `ε` in
total variation.
-/

namespace ThresholdCounting.Guard7
open Finset ProductPanel
open ThresholdCounting.ProjectionGuard ThresholdCounting.ProjectionGuard.GuardPanel
open ThresholdCounting.ProjectionGuard.GuardList
noncomputable section

variable {ι D K F : Type} [DecidableEq D] [Fintype D] [DecidableEq ι] [Fintype ι]
    [Fintype K] [DecidableEq K] [Fintype F] {d : ℕ}

omit [Fintype D] in
theorem fixed_eq_pin (μ : D → Bool → ℚ) (s : Finset D) (x : D → Bool) :
    fixed μ s x = Families.pin (A := fun _ : D => Bool) μ s x := by
  funext i b
  by_cases hi : i ∈ s
  · by_cases hb : b = x i <;> simp [fixed, pinQ, Families.pin, restrictBits, hi, hb]
  · simp [fixed, pinQ, Families.pin, hi]

variable (L E : F → ι → D → ℚ) (θ : F → ι → ℚ) (β : F → K → ι → ℚ) (τ : F → K → ℚ)
    (sparse : ∀ f i, (rowSupport (realRows (E f)) i).card ≤ d) (μ : D → Bool → ℚ)

/-- The answer map of one family. -/
def famAnswer (f : F) : (D → Bool) → (K → Bool) := answer (L f) (E f) (θ f) (β f) (τ f)

/-- One estimator for all the families: the guard estimator of each family at
the prefix, with the pinned coordinates made deterministic. -/
def famEst {ξ : ℚ} (hξ : 0 < ξ) :
    Families.Estimator D (fun _ : D => Bool) (fun _ : F => (K → Bool)) :=
  fun s x f => prefixLawX (L f) (E f) (θ f) (β f) (τ f) (sparse f) μ hξ s x

include sparse in
omit [Fintype F] in
theorem famEst_valid (hw : ∀ i b, 0 ≤ μ i b) (total : ∀ i, ∑ b, μ i b = 1)
    {ξ : ℚ} (hξ : 0 < ξ) (h1 : ξ ≤ 1) :
    Families.Valid (A := fun _ : D => Bool) μ (famAnswer L E θ β τ)
      (famEst L E θ β τ sparse μ hξ) ξ := by
  intro s x _
  refine ⟨fun f o => (prefixLawX_spec (L f) (E f) (θ f) (β f) (τ f) (sparse f) μ hw total
    ξ hξ h1 s x).1 o, fun f S => ?_⟩
  have h := (prefixLawX_spec (L f) (E f) (θ f) (β f) (τ f) (sparse f) μ hw total
    ξ hξ h1 s x).2.2 S
  have hatom : ∑ a ∈ S, atom (fixed μ s x) (answer (L f) (E f) (θ f) (β f) (τ f)) a =
      eventMass (A := fun _ : D => Bool) (Families.pin (A := fun _ : D => Bool) μ s x)
        (fun y => decide (famAnswer L E θ β τ f y ∈ S)) := by
    rw [← fixed_eq_pin μ s x]
    exact Families.atom_sum (A := fun _ : D => Bool) _ _ S
  rw [← hatom]
  exact h.trans (by linarith only [hξ])

/-- Theorem 7 for `H` separate families: the common list has Theorem 5's
length `⌈8 (K + ⌈log₂ H⌉) / ε²⌉`, consists of supported words, and for each
family separately its answer law is within `ε` in total variation. -/
theorem families_list (hw : ∀ i b, 0 ≤ μ i b) (total : ∀ i, ∑ b, μ i b = 1)
    {ε : ℚ} (he : 0 < ε) (h1 : ε ≤ 1) {Kb : ℕ} (hK : 2 ^ Fintype.card K ≤ Kb) :
    let htol : 0 < Families.tolerance D ε := by unfold Families.tolerance; positivity
    let xs := Families.list (A := fun _ : D => Bool) μ (fun _ => letters) (panelOrder D)
      (famAnswer L E θ β τ) (famEst L E θ β τ sparse μ htol) (Families.rate ε)
      (Families.listLength Kb (Fintype.card F) ε)
    (∀ j, 0 < wordMass (A := fun _ : D => Bool) μ (xs j)) ∧
      ∀ (f : F) (event : (K → Bool) → Bool),
        |eventFrequency (A := fun _ : D => Bool) xs (event ∘ famAnswer L E θ β τ f) -
          eventMass (A := fun _ : D => Bool) μ (event ∘ famAnswer L E θ β τ f)| ≤ ε := by
  intro htol
  have hle : Families.tolerance D ε ≤ 1 := by
    unfold Families.tolerance
    rw [div_le_one (by positivity)]
    nlinarith only [h1, he, show (0 : ℚ) ≤ (Fintype.card D : ℚ) by positivity]
  have hKb : ∀ _f : F, Fintype.card (K → Bool) ≤ Kb := by
    intro _f
    simpa [Fintype.card_fun] using hK
  exact Families.list_spec (A := fun _ : D => Bool) hw total (panelOrder D) he hKb
    (famEst_valid L E θ β τ sparse μ hw total htol hle)

end
end ThresholdCounting.Guard7
