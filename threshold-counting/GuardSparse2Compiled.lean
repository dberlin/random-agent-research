module

public import GuardSparse2Patch
public import GuardSparse2Weight
public import GcostData

@[expose] public section

/-! Compiled independent sets. The proof fields certify stored data; neither
real projections nor an oracle for their answers are used to compute a bit. -/
namespace ThresholdCounting.Gcost
open Finset Counted Guard7 ProjectionGuard ProjectionGuard.GuardPanel ProjectionGuard.Sparse2
noncomputable section

variable {ι D : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D]
    {L E : ι → D → ℚ} {d : ℕ} (θ : ι → ℚ) (H : SparseDiff (realRows L) (realRows E) d)
    (I : IndependentSet (realRows L))

structure Compiled where
  prep : SparsePrep ι D
  valid : Prepared H I (gdata L E θ) prep
  sheets : List ((H.pin I → Bool) × (ι → LocalBits D))
  stored : sheets = (sparseSheets E θ I.val prep (H.pin I)).val

def compileSparse : Counted (Compiled θ H I) :=
  let p := sparsePrepare L E I.val (H.pin I)
  let t := sparseSheets E θ I.val p.val (H.pin I)
  let hp := (sparsePrepare_spec H I (fits_L (θ := θ)) fits_E).1
  ⟨⟨p.val,hp,t.val,rfl⟩, (Fintype.card D + 1) + (p.cost + t.cost)⟩

theorem compileSparse_cost :
    let b := gdata L E θ
    let m := Fintype.card ι
    let n := Fintype.card D
    (compileSparse θ H I).cost ≤ n + 1 +
      (sparsePrepareCost b m n + sparseSheetsCost b m n d I.val.card) := by
  have hp := sparsePrepare_spec H I (fits_L (E := E) (θ := θ)) fits_E
  exact Nat.add_le_add le_rfl (Nat.add_le_add hp.2 (sparseSheets_cost hp.1 fits_E fits_theta))

variable {θ H I}

/-- An erased certificate connects the result of the charged search with
its table entry; the continuation gets only that entry, not a new table. -/
def Compiled.fetch (c : Compiled θ H I) (a : H.pin I → Bool) :
    Counted {t : ι → LocalBits D // (a,t) ∈ (sparseSheets E θ I.val c.prep (H.pin I)).val} :=
  let u := cwordLookup (H.pin I) a c.sheets
  have hu : u.val = some (sparseSheet E θ I.val c.prep (H.pin I) a).val := by
    unfold u
    rw [c.stored]
    exact cwordLookup_table _ _ _
  have h : u.val.isSome := by rw [hu]; rfl
  have ht : u.val.get h = (sparseSheet E θ I.val c.prep (H.pin I) a).val := by
    simp only [hu, Option.get_some]
  ⟨⟨u.val.get h, (cwordTable_mem _ _ _ _).mpr ht⟩, u.cost⟩

theorem Compiled.fetch_cost (c : Compiled θ H I) (a : H.pin I → Bool) :
    (c.fetch a).cost ≤ 2^(H.pin I).card * ((H.pin I).card * (2*(H.pin I).card+3)+1) := by
  refine (cwordLookup_cost (H.pin I) a c.sheets).trans_eq ?_
  rw [c.stored, sparseSheets, cwordTable_length]

theorem Compiled.sign (c : Compiled θ H I) (η : I.val → Bool) :
    (sparseWeight I.val c.prep.orient η).val = decide ((explicitGuard θ H).wt I η = -1) :=
  sparseWeight_val _ _ _ _ (sparseWeight_orientation θ H I _ c.valid.orient)

#print axioms compileSparse_cost
#print axioms Compiled.fetch_cost
#print axioms Compiled.sign
end
end ThresholdCounting.Gcost
