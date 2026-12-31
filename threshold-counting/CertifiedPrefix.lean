module

public import CertifiedTables
public import FamilyStored
public import MonoFamiliesCall

@[expose] public section
namespace ThresholdCounting.Certified.Panel
open Counted Finset ProductPanel Families

variable {I : Type} {A : I → Type} [DecidableEq I] [∀ i, DecidableEq (A i)]
  (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (io : Order I)
  (s : Finset I) (x : Word A)

/-- Copy the conditional product law, including a scan of the prefix, word and
letter roster and a read and write of the resulting rational for each slot. -/
def copy : Counted (∀ i, A i → ℚ) :=
  cfillD (Q := fun i => A i → ℚ) (fun i =>
    cfillD (Q := fun _ : A i => ℚ) (fun b =>
      let q := Families.pin w s x i b
      ⟨q, 3 * io.items.length + 2 * (letters i).items.length + 2 * scalarBits q + 3⟩)
      (fun _ => 0) (letters i).items) (fun _ _ => 0) io.items

lemma copy_val : (copy w letters io s x).val = Families.pin w s x := by
  rw [copy, cfillD_val]
  funext i b
  exact cfillD_apply _ _ _ b ((letters i).all b)

lemma copy_cost {L : ℕ} (hv : io.items.length ≤ L) (ha : ∀ i, (letters i).items.length ≤ L)
    (hq : ∀ i b, scalarBits (Families.pin w s x i b) ≤ L) :
    (copy w letters io s x).cost ≤ L * (L * (7*L+3+1) + 1) := by
  refine (cfillD_cost _ _ _ (c := L * (7*L+3+1)) ?_).trans (Nat.mul_le_mul_right _ hv)
  intro i
  refine (cfillD_cost _ _ _ (c := 7*L+3) ?_).trans (Nat.mul_le_mul_right _ (ha i))
  intro b
  change 3 * io.items.length + 2 * (letters i).items.length +
    2 * scalarBits (Families.pin w s x i b) + 3 ≤ _
  have := ha i
  have := hq i b
  omega

variable [Fintype I] [∀ i, Fintype (A i)] {K : Type} [Fintype K] [DecidableEq K]
  {J : K → Type} [∀ i, Fintype (J i)] {d : ℕ} {τ : ℚ}
  (ko : Order K) (js : ∀ i, Order (J i)) (po : Order (K → Bool))
  (f : ∀ i, J i → RationalTable A d) (a : K → ℚ) (D U : K → ℕ) (ht : 0 < τ)

/-- Read every answer pattern from this run's stored rows. Pinning changes
only the law, so the original final-score certificates are still valid. -/
def query : Counted ((K → Bool) → ℚ) := do
  let μ ← copy w letters io s x
  (tablesRun letters io f a μ ko js D U ht).readout fun _ r => MonoFamilies.cread ko po r.2

def estimate (o : K → Bool) : ℚ :=
  eventFrequency (tablesRun letters io f a (Families.pin w s x) ko js D U ht).val.1
    fun y => decide (comparisons RationalTable.value f a y = o)

variable (hd : Clears (frac f a) D)
    (hu : ∀ y i, (scores (cleared (frac f a) D) y i).natAbs ≤ U i)
    (hw : ∀ i b, 0 ≤ w i b) (total : ∀ i, ∑ b, w i b = 1)
include hd hu hw total

lemma query_val : (query w letters io s x ko js po f a D U ht).val =
    estimate w letters io s x ko js f a D U ht := by
  simp only [query, SizedRun.readout_eq, bind_val, copy_val]
  have ans := (tables letters io f a (Families.pin w s x) ko js D U hd hu
    (pin_nonneg hw s x) (pin_total total s x) ht).2.2.1
  exact MonoFamilies.cread_val ko po _
    (tablesRun letters io f a (Families.pin w s x) ko js D U ht).val.1
    (comparisons RationalTable.value f a) (fun j => funext (ans j))

lemma valid :
    (∀ o, 0 ≤ estimate w letters io s x ko js f a D U ht o) ∧
    ∀ S : Finset (K → Bool), |∑ o ∈ S, estimate w letters io s x ko js f a D U ht o -
      eventMass (Families.pin w s x) (fun y => decide (comparisons RationalTable.value f a y ∈ S))| ≤ τ := by
  have cert := (tables letters io f a (Families.pin w s x) ko js D U hd hu
    (pin_nonneg hw s x) (pin_total total s x) ht).2.2.2.1
  refine ⟨fun o => (cert fun p => decide (p = o)).1.1, fun S => ?_⟩
  unfold estimate
  rw [frequency_sum _ (comparisons RationalTable.value f a) S]
  exact (cert fun p => decide (p ∈ S)).2.trans (by linarith)

end ThresholdCounting.Certified.Panel
