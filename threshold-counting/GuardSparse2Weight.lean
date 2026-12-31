module

public import GuardSparse2Scan
public import GuardSparse2Main

@[expose] public section

namespace ThresholdCounting.Gcost
open Finset Counted ThresholdCounting.Guard7
open ThresholdCounting.ProjectionGuard ThresholdCounting.ProjectionGuard.GuardPanel
open ThresholdCounting.ProjectionGuard.Sparse2
noncomputable section

variable {ι D : Type} [Fintype ι]

/-- Charge for listing and visiting a row, two full-width bit lookups,
a comparison and a parity update. -/
def weightList (R : Finset ι) (o : ι → Bool) (η : R → Bool) : List R → Counted Bool
  | [] => pure false
  | i :: is => do
    tick (2 * Fintype.card ι + 4)
    let b ← weightList R o η is
    pure (if η i = o i then b else !b)

private theorem weightList_val (R : Finset ι) (o : ι → Bool) (η : R → Bool) (is : List R) :
    (is.map (fun i => if η i = o i then (1 : ℝ) else -1)).prod =
      if (weightList R o η is).val then -1 else 1 := by
  induction is with
  | nil => simp [weightList]
  | cons i is ih =>
    rw [List.map_cons, List.prod_cons, ih]
    by_cases h : η i = o i <;> cases hb : (weightList R o η is).val <;>
      simp [weightList, h, hb]

private theorem weightList_cost (R : Finset ι) (o : ι → Bool) (η : R → Bool) (is : List R) :
    (weightList R o η is).cost = is.length * (2 * Fintype.card ι + 4) := by
  induction is with
  | nil => simp [weightList]
  | cons i is ih => simp [weightList, ih, Nat.succ_mul, Nat.add_comm]

/-- Negative sign bit for a patched pattern, using only the cached orientations. -/
def sparseWeight (R : Finset ι) (o : ι → Bool) (η : R → Bool) : Counted Bool :=
  weightList R o η (univ : Finset R).toList

def sparseWeightCost (m : ℕ) := m * (2 * m + 4)

theorem sparseWeight_cost (R : Finset ι) (o : ι → Bool) (η : R → Bool) :
    (sparseWeight R o η).cost ≤ sparseWeightCost (Fintype.card ι) := by
  rw [sparseWeight, weightList_cost, length_toList, card_univ, Fintype.card_coe]
  exact Nat.mul_le_mul_right _ (card_le_univ R)

variable [Fintype D] {d : ℕ}

theorem sparseWeight_val {L E : ι → D → ℝ} {θ : ι → ℝ} {e : ι → ℕ} {weak : ι → Bool}
    (G : SparseGuard L E θ e weak d) (I : IndependentSet L) (o : ι → Bool) (η : I.val → Bool)
    (ho : ∀ i ∈ I.val, o i = G.orientAt I i) :
    (sparseWeight I.val o η).val = decide (G.wt I η = -1) := by
  have h : G.wt I η = if (sparseWeight I.val o η).val then -1 else 1 := by
    unfold sparseWeight SparseGuard.wt
    rw [← weightList_val, prod_map_toList]
    exact prod_congr rfl fun i _ => by rw [ho i i.property]
  rw [h]
  cases (sparseWeight I.val o η).val <;> norm_num

variable [DecidableEq ι] [DecidableEq D]

theorem sparseWeight_orientation {L E : ι → D → ℚ} (θ : ι → ℚ)
    (H : SparseDiff (realRows L) (realRows E) d) (I : IndependentSet (realRows L))
    (o : ι → Bool) (ho : ∀ i : I.val, o i = orientationQ I i) :
    ∀ i ∈ I.val, o i = (explicitGuard θ H).orientAt I i := by
  intro i hi
  exact (ho ⟨i, hi⟩).trans (explicitGuard_orientation θ H I (fun _ => false) ⟨i, hi⟩).symm

#print axioms sparseWeight_cost
#print axioms sparseWeight_val
#print axioms sparseWeight_orientation

end
end ThresholdCounting.Gcost
