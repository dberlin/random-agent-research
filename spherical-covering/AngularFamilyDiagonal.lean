module

public import AngularFamilyCenter
public import AngularFamilyValueBatch
public import AngularFamilyHigh

/-! The three Bernstein comparisons are independent of the signed coefficient
replay. Both pieces of evidence apply to the entire closed interval, without
choosing a new table at each K. -/

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Family46
open Set (Icc)

structure DiagonalCertificate : Prop where
  partialRows : Replay.Covers 0 256
  pairedRows : JetBatch.Covers 0 256
  price : uTable.passesJet 12 3400 1550000 = true
  partialX : uxTable.passes 112 14000 = true
  balance : vTable.passes 6 600 = true

variable {K : ℝ}

theorem DiagonalCertificate.budgets (h : DiagonalCertificate) (hk : K ∈ Icc (6:ℝ) 7) :
    (family.data 46 K).Budgets 46 K := by
  obtain ⟨hu,hv⟩ := JetBatch.fits h.pairedRows
  have hx := Replay.fits (h.partialRows.join High.covers)
  exact ⟨uTable.price hu h.price hk, uxTable.partialX hx h.partialX hk,
    balance_of_fit hv h.balance hk⟩

theorem DiagonalCertificate.inputs (h : DiagonalCertificate) (hk : K ∈ Icc (6:ℝ) 7)
    (hm : MiddleControls K) : AngularInputs 46 K .initial :=
  inputs_of_middle hk (h.budgets hk) hm

end SphericalCovering.AngularLoss.AngularRoot.Cell.Family46
