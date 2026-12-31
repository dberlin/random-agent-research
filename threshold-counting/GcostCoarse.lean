module

public import GcostBudget

@[expose] public section

namespace ThresholdCounting.Gcost
open Finset Counted ProductPanel Guard7 ProjectionGuard ProjectionGuard.GuardPanel
open ThresholdCounting.ProjectionGuard.Gcost
open scoped Classical
noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 100000

variable {ι D K : Type} [Fintype ι] [Fintype D]
    [Fintype K] {d : ℕ} {L E : ι → D → ℚ} {θ : ι → ℚ}
    {β : K → ι → ℚ} {τ : K → ℚ} {μ : D → Bool → ℚ} {ε ξ : ℚ} {T : ℕ}

/-- Absorb both width products and the term count into the coarser base. -/
lemma coarse_base [Nonempty K] {r : ℕ}
    (hr : ∀ I : IndependentSet (realRows L), I.val.card ≤ r)
    (hn : sourceSize L E θ β τ μ ε ≤ T) :
    base L E θ β τ μ ε ≤ (T^(r + Fintype.card K) + ⌈1/ε⌉₊)^15 := by
  have hdata := source_data hn
  have h2 : 2 ≤ T := by unfold sourceSize at hn; omega
  have ht : 1 ≤ T := by omega
  have hwidth : T ^ 10 + 2 ≤ T ^ 11 := by
    rw [show 11 = 10 + 1 from rfl, pow_succ T 10]
    have := pow_ge h2 (show 0 < 10 by decide); nlinarith
  have hb : widthStar L E θ β τ ≤ (T^(r + Fintype.card K))^11 := by
    rw [widthStar, GuardPanel.star, ← pow_mul, Nat.mul_comm _ 11, pow_mul, Nat.add_comm r, pow_add]
    refine Nat.mul_le_mul ?_ (Finset.sup_le_iff.mpr fun I _ => ?_)
    · rw [← card_univ, ← prod_const]
      exact prod_le_prod fun l _ => (bits_le β τ l).trans ((Nat.add_le_add
        ((dataBits_top (L+E) θ β τ l).trans hdata) le_rfl).trans hwidth)
    · refine le_trans ?_ (Nat.pow_le_pow_right (show 0 < T^11 by positivity) (hr I))
      rw [← prod_const]
      exact prod_le_prod fun i _ => (bits_le (L+E) θ i).trans ((Nat.add_le_add
        ((dataBits_bottom (L+E) θ β τ i).trans hdata) le_rfl).trans hwidth)
  have ha : termsA L ≤ (T^(r + Fintype.card K))^4 := by
    have hm : Fintype.card ι + 1 ≤ T := by unfold sourceSize at hn; omega
    have h1 : r + 1 ≤ T^r := le_trans (Nat.lt_two_pow_self (n := r)) (Nat.pow_le_pow_left h2 _)
    have h2' : 2 * (Fintype.card ι + 1) ≤ T ^ 3 := by
      refine (Nat.mul_le_mul h2 hm).trans ?_
      rw [← sq]; exact Nat.pow_le_pow_right ht (by decide)
    refine (term_card_le_pow hr).trans ((Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2' _)).trans ?_)
    rw [← pow_mul, ← pow_add, ← pow_mul]
    exact Nat.pow_le_pow_right ht (by omega)
  let X := T^(r + Fintype.card K) + ⌈1/ε⌉₊
  have hX : T ≤ X := (Nat.le_self_pow (by have := Fintype.card_pos (α := K); omega) T).trans
    (Nat.le_add_right _ _)
  have hX2 := h2.trans hX
  have : Fact (2 ≤ X) := ⟨hX2⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have := pw_of_le (hn.trans hX)
  have := pw_of_pow (hb.trans (Nat.pow_le_pow_left (show T^(r + Fintype.card K) ≤ X from Nat.le_add_right _ _) _))
  have := pw_of_pow (ha.trans (Nat.pow_le_pow_left (show T^(r + Fintype.card K) ≤ X from Nat.le_add_right _ _) _))
  have := pw_of_le (show ⌈1/ε⌉₊ ≤ X from Nat.le_add_left _ _)
  unfold base
  exact (Nat.add_le_add le_rfl (ceil_div_mul _)).trans (Pw.bound1 X _ hX2 (by decide))

end
end ThresholdCounting.Gcost
