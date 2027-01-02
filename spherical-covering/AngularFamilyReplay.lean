module

public import AngularFamilyWindow
public import AngularFamilyBatch
import all AngularFamilyCharge

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Replay
open Set (Icc)
open Finset

/-- A single block uses the same two-parity recurrence window for all
its rows. The chosen precision is in bits after the binary point. -/
def test (b start count : ℕ) : Bool :=
  decide (240 ≤ b ∧ b ≤ 2304) && Batch.check (Moments.block b start count) b start count

def Good (i : ℕ) : Prop := ∀ K ∈ Icc (6:ℝ) 7,
  |uxCoeff K i - tableCoeff K i| * (2.33^i + (i:ℝ)*2.33^(i-1)) ≤
    (Charge.allowance i : ℝ) / 10^23

def Covers (lo hi : ℕ) : Prop := ∀ i, lo ≤ i → i < hi → Good i

theorem sound {b start count : ℕ} (h : test b start count = true) :
    Covers start (start+count) := by
  rw [test,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hl,hu⟩,hc⟩ := h
  intro i hi hi' K hk
  obtain ⟨_,_,he,ht⟩ := Batch.certified hl (fun _ h₀ h₁ => Moments.block_valid hu h₀ h₁) hc i hi hi'
  exact Charge.row he ht hk

theorem Covers.join {l m n : ℕ} (ha : Covers l m) (hb : Covers m n) : Covers l n := by
  intro i hl hn
  rcases lt_or_ge i m with hi|hi
  · exact ha i hl hi
  exact hb i hi hn

theorem fits (h : Covers 0 1152) : uxTable.Fits := by
  apply fits_of_charge
  intro K hk
  refine le_trans (b := ∑ i ∈ range 1152, (Charge.allowance i : ℝ)/10^23)
    (sum_le_sum fun i hi => h i (Nat.zero_le _) (mem_range.mp hi) K hk) ?_
  rw [← sum_div,div_le_iff₀ (by norm_num)]
  exact Charge.total.trans (by norm_num)

end SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Replay
