module

public import AngularIntegerProof
public import AngularScalarProof
public import AngularRootQuotientLoss
public import AngularRootTruncation
public import AngularRootPowerTable

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.MiddleTicks
open Finset Exterior Expansion.Stream
local notation "Q" => Division.quotient (Expansion.speed 46 6.5)

private lemma joined_loss {N : ℕ} {p c : ℕ → ℕ → ℝ} (hN : 145 ≤ N)
    (hf : ∑ a ∈ range 145, ∑ j ∈ range 1123,
      |p a j - (if a < 89 ∧ j < 125 then c a j else 0)| ≤ 8e-7)
    (ht : ∑ a ∈ Ico 145 N, ∑ j ∈ range 1123, |p a j| ≤ 1e-7) :
    ∑ a ∈ range N, ∑ j ∈ range 1123,
      |p a j - (if a < 89 ∧ j < 125 then c a j else 0)| ≤ 9.8e-7 := by
  rw [← sum_range_add_sum_Ico _ hN]
  refine (add_le_add hf (le_trans (le_of_eq ?_) ht)).trans (by norm_num)
  refine sum_congr rfl fun a ha => sum_congr rfl fun j _ => ?_
  have := (mem_Ico.mp ha).1
  rw [ite_eq_right (by omega), sub_zero]

/-- The finite lattice budgets include the discarded high spatial powers.
Only the time tails beyond row 144 still need the quotient recurrence. -/
theorem fits
    (hd : ∑ a ∈ range 145, ∑ j ∈ range 1123,
      |Q (Q OffAxis.Ugrid) a j - (if a < 89 ∧ j < 125 then tables.d a j else 0)| ≤ 8e-7)
    (he : ∑ a ∈ range 145, ∑ j ∈ range 1123,
      |Q OffAxis.Vgrid a j - (if a < 89 ∧ j < 125 then tables.e a j else 0)| ≤ 8e-7)
    (hu : ∀ j, |Q OffAxis.Ugrid 144 j| ≤ 1e-17)
    (huu : ∀ j, |Q (Q OffAxis.Ugrid) 144 j| ≤ 1e-17)
    (hv : ∀ j, |Q OffAxis.Vgrid 144 j| ≤ 1e-17) : tables.Fits := by
  intro T ht x hx hne
  have hr : axis 46 6.5 T = Expansion.speed 46 6.5 * T := by
    simp only [Expansion.speed, axis, mul_one]
  rw [hr] at hne
  refine ⟨?_, ?_, scalar_fits T hx⟩
  · rw [hr, OffAxis.U_table, Division.second_table OffAxis.U_support hne]
    exact truncation _ _ (by decide : 89 ≤ 2278) ht hx
      (joined_loss (by decide) hd (tail_loss₂ (fun a j h => OffAxis.U_support a j (.inl h)) hu huu le_rfl))
  · rw [hr, OffAxis.V_table, Division.first_table OffAxis.V_support hne]
    exact truncation _ _ (by decide : 89 ≤ 1155) ht hx
      (joined_loss (by decide) he (tail_loss (fun a j h => OffAxis.V_support a j (.inl h)) hv (by decide)))

end SphericalCovering.AngularLoss.AngularRoot.Cell.MiddleTicks
