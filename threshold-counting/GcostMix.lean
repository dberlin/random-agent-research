module

public import GcostEntries
public import GcostMainEst

@[expose] public section

/-! Uniform bit and cost bounds for a signed mixture on dependent finite key spaces.
Multiplying denominators is safe here; no common-denominator assumption is used. -/

namespace ThresholdCounting.Gcost
open Finset Counted ProductPanel Guard7 ProjectionGuard ProjectionGuard.GuardPanel
open ThresholdCounting.ProjectionGuard.Gcost
open scoped Classical
noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 100000

section Repair
variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {T : ℕ} {m : Ω → ℚ}

lemma repair_fits {g : ℕ} (hm : ∀ o, Fits (m o) g) (o : Ω) :
    Fits ((crepair m).val o) (g + (g+1)*Fintype.card Ω) := by
  rw [crepair_val, SignedLaw.repair]
  have hc (y) : Fits (max (m y) 0) g := by rw [← cmax0_val]; exact cmax0_fits (hm y)
  exact (hc o).div ((Fits.sum univ _ hc).mono
    (by rw [card_univ]))

lemma repair_poly (ht : 2 ≤ T) (hk : Fintype.card Ω ≤ T) (hm : ∀ o, Fits (m o) (mixBits T)) :
    (crepair m).cost ≤ T^60 ∧ ∀ o, Fits ((crepair m).val o) (T^60) := by
  have : Fact (2 ≤ T) := ⟨ht⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have := pw_of_le (le_refl T)
  have := pw_of_le hk
  constructor
  · exact (crepair_cost hm (Nat.le_add_right _ _) (Nat.le_add_left _ _)).trans
      (Pw.bound1 T _ ht (by decide))
  · exact fun o => (repair_fits hm o).mono (Pw.bound1 T _ ht (by decide))
end Repair

lemma rosterEstimate_bound {Ω P : Type} [Fintype Ω] [DecidableEq Ω] {A : P → Type} {U : ℕ}
    (o : ProductPanel.Order (Σ p, A p)) (make : ∀ p, A p → Counted (MixEntry Ω))
    (hu : 2 ≤ U) (hlen : o.items.length ≤ U) (hk : Fintype.card Ω ≤ U)
    (hc : ∀ p a, (make p a).cost ≤ U^4)
    (hw : ∀ p a, Fits (make p a).val.weight U)
    (hv : ∀ p a y, Fits ((make p a).val.vector y) U) :
    let r : Counted (Ω → ℚ) := do crepair (← rosterMix o make)
    r.cost ≤ U^65 ∧ ∀ y, Fits (r.val y) (U^65) := by
  obtain ⟨hm, hf⟩ := rosterMix_bound o make hu hlen hk hc hw hv
  obtain ⟨hr, hfits⟩ := repair_poly hu hk hf
  have : Fact (2 ≤ U) := ⟨hu⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have := pw_of_le (le_refl U)
  exact ⟨(Nat.add_le_add hm hr).trans (Pw.bound1 U _ hu (by decide)),
    fun y => (hfits y).mono (Nat.pow_le_pow_right (by omega) (by decide))⟩

#print axioms rosterEstimate_bound

end
end ThresholdCounting.Gcost
