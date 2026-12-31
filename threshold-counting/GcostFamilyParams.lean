module

public import GcostBudget
public import FamilySetup

@[expose] public section

/-! Length estimate for the shared family setup. The family count enters
the outer selector but not the panel exponent. -/

namespace ThresholdCounting.Gcost
open Finset Counted ProductPanel Guard7 ProjectionGuard ProjectionGuard.GuardPanel
open ThresholdCounting.ProjectionGuard.Gcost
open scoped Classical
noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 100000

lemma family_length {ε : ℚ} {k H T : ℕ} (ht : 2 ≤ T) (hk : k ≤ T) (hH : H ≤ T)
    (he : 0 < ε) (hp : ⌈1/ε⌉₊ ≤ T) : Families.listLength k H ε ≤ T^10 := by
  have : Fact (2 ≤ T) := ⟨ht⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have := pw_of_le hk
  have := pw_of_le hH
  have := pw_of_le hp
  refine le_trans (b := 8 * (k+H) * ⌈1/ε⌉₊ ^ 2) ?_ (Pw.bound1 T _ ht (by decide))
  unfold Families.listLength
  rw [Nat.ceil_le, div_eq_mul_one_div, show (1 : ℚ)/ε^2 = (1/ε)^2 by rw [div_pow, one_pow]]
  have hj : ((Nat.clog 2 H : ℕ) : ℚ) ≤ H := by
    exact_mod_cast Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hr := Nat.le_ceil (1/ε)
  push_cast
  have h0 : (0 : ℚ) ≤ 1/ε := by positivity
  gcongr

end
end ThresholdCounting.Gcost
