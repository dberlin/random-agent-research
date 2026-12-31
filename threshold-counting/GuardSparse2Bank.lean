module

public import GuardSparse2Compiled
public import GuardSparse2Keys
public import GuardSparse2Poly

@[expose] public section

namespace ThresholdCounting.Gcost
open Finset Counted ProductPanel Guard7 ProjectionGuard ProjectionGuard.GuardPanel
open ProjectionGuard.Sparse2 ProjectionGuard.Gcost
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 100000

variable {ι D : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D]
    {L E : ι → D → ℚ} {d : ℕ}

/-- Attach the rational independence check to each enumerated mask. -/
def sparseRoster (L : ι → D → ℚ) : Finset (IndependentSet (realRows L)) :=
  (cterms L).val.attach.image fun I =>
    ⟨I.val, (mem_filter.mp (Eq.mp
      (congrArg (fun s : Finset (Finset ι) => I.val ∈ s) (cterms_val (L := L))) I.property)).2⟩

lemma sparseRoster_full (L : ι → D → ℚ) : sparseRoster L = univ := by
  apply eq_univ_of_forall
  intro I
  have hi : I.val ∈ (cterms L).val := by rw [cterms_val]; exact mem_filter.mpr ⟨mem_univ _,I.property⟩
  exact mem_image.mpr ⟨⟨I.val,hi⟩,mem_attach _ _,Subtype.ext rfl⟩

lemma sparseRoster_length (L : ι → D → ℚ) : (sparseRoster L).toList.length ≤ termsA L := by
  rw [length_toList, sparseRoster_full, ← card_terms, term_card]
  simpa only [sum_const,smul_eq_mul,mul_one] using
    (sum_le_sum (s := univ) (fun (I : IndependentSet (realRows L)) _ =>
      show 1 ≤ (2 : ℕ)^I.val.card from Nat.pos_of_ne_zero (by positivity)))

variable (θ : ι → ℚ) (H : SparseDiff (realRows L) (realRows E) d)

abbrev SparseBank := ∀ I : IndependentSet (realRows L), Compiled θ H I

/-- The only default is an empty slot. Every slot is filled exactly once
on the duplicate-free independent roster, before any signing is used. -/
def sparseSlots := Families.cfillD (Q := fun I => Option (Compiled θ H I))
  (fun I => do let r ← compileSparse θ H I; pure (some r)) (fun _ => none)
  (sparseRoster L).toList

theorem sparseSlots_val (I : IndependentSet (realRows L)) :
    (sparseSlots θ H).val I = some (compileSparse θ H I).val := by
  unfold sparseSlots
  rw [Families.cfillD_apply _ _ _ I (by simp [sparseRoster_full])]
  rfl

def sparseBank : Counted (SparseBank θ H) :=
  let slots := sparseSlots θ H
  have hf (I) : (slots.val I).isSome := by unfold slots; rw [sparseSlots_val]; rfl
  ⟨fun I => (slots.val I).get (hf I), (cterms L).cost + slots.cost⟩

theorem sparseBank_val (I : IndependentSet (realRows L)) :
    (sparseBank θ H).val I = (compileSparse θ H I).val := by
  simp only [sparseBank,sparseSlots_val,Option.get_some]

#print axioms sparseRoster_length
#print axioms sparseBank_val
end
end ThresholdCounting.Gcost
