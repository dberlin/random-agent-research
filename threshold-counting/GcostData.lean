module

public import GcostExecGuard
public import Guard7Count

@[expose] public section

/-! The rational input used by the sign solver. In particular this length sees
the two supplied matrices even when their entries cancel in the sum. -/

namespace ThresholdCounting.Gcost
open Finset Counted ProductPanel Guard7 ProjectionGuard ProjectionGuard.GuardPanel
open ThresholdCounting.ProjectionGuard.Gcost
open scoped Classical
noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 100000

variable {ι D : Type} [Fintype ι] [Fintype D]

def gdata (L E : ι → D → ℚ) (θ : ι → ℚ) : ℕ :=
  (∑ i, ∑ j, scalarBits (L i j)) + (∑ i, ∑ j, scalarBits (E i j)) + (∑ i, scalarBits (θ i))

variable {L E : ι → D → ℚ} {θ : ι → ℚ}

private lemma entry_le (L : ι → D → ℚ) (p : ι) (q : D) :
    scalarBits (L p q) ≤ ∑ i, ∑ j, scalarBits (L i j) :=
  (single_le_sum (f := fun j => scalarBits (L p j)) (fun _ _ => Nat.zero_le _) (mem_univ q)).trans
    (single_le_sum (f := fun i => ∑ j, scalarBits (L i j))
      (fun _ _ => Nat.zero_le _) (mem_univ p))

theorem fits_L (p : ι) (q : D) : Fits (L p q) (gdata L E θ) :=
  Fits.ofBits (((entry_le L p q).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _))

theorem fits_E (p : ι) (q : D) : Fits (E p q) (gdata L E θ) :=
  Fits.ofBits (((entry_le E p q).trans (Nat.le_add_left _ _)).trans (Nat.le_add_right _ _))

theorem fits_theta (p : ι) : Fits (θ p) (gdata L E θ) :=
  Fits.ofBits ((single_le_sum (f := fun i => scalarBits (θ i)) (fun _ _ => Nat.zero_le _)
    (mem_univ p)).trans (Nat.le_add_left _ _))

end
end ThresholdCounting.Gcost
