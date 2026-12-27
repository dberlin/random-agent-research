module

public import Thm6_Dimension
public import Thm6_Root

/-! The dimension and surplus estimates use the very same crossing, whether
monomials are indexed by nonempty supports or by shifted binomial degrees. -/
@[expose] public section
namespace SelectiveLookup.Thm6.AffineXor
open Finset Filter Real Thm6S

theorem L_eq_count (k z : ℕ) : L k z = coeffCount k z := by
  unfold L coeffCount
  symm
  refine sum_bij (fun j _ => j + 1) ?_ ?_ ?_ (fun _ _ => rfl)
  · simp only [mem_range,mem_Icc]; omega
  · intro i _ j _ h; omega
  · intro j hj
    rw [mem_Icc] at hj
    exact ⟨j - 1, mem_range.mpr (by omega), by omega⟩

theorem crossing_eq {k : ℕ} (hk : 0 < k) (M : ℕ) : a₀ k M = Thm6.a₀ k M := by
  apply Nat.le_antisymm
  · apply a₀_le
    rw [L_eq_count, ← a₀_le_iff hk]
  · rw [a₀_le_iff hk, ← L_eq_count]
    exact a₀_spec hk M

/-- The address dimension may depend on the circuit and on the affine
restriction. The threshold for `M` depends only on the fixed arity. -/
theorem theorem6_surplus {k : ℕ} (hk : 2 ≤ k) :
    ∀ᶠ M : ℕ in atTop, ∀ {a z : ℕ} (C : Network a M k) (D : Vec z →ᵃ[ZMod 2] Vec a)
      {τ : ℝ}, C.Separated D τ → 0 ≤ τ → τ < 1 → (z : ℝ) ≤ 2 * rootScale k M →
      a₀ k M ≤ z ∧ logb 2 (1 / τ) < (z : ℝ) - (a₀ k M : ℝ) + 4 := by
  filter_upwards [theorem6_bias_gap hk] with M gap
  intro a z C D τ sep hτ ht hz
  have ha := (C.dimension D sep ht).2
  refine ⟨ha, ?_⟩
  rw [← crossing_eq (by omega : 0 < k) M] at gap
  obtain ⟨hs, he, hm⟩ := gap z ha hz
  rw [← L_eq_count, ← he] at hm
  have hb := (C.bias_exponent D sep hs hτ hm).2
  rw [Nat.cast_add, Nat.cast_sub ha, Nat.cast_ofNat] at hb
  linarith only [hb]

#print axioms crossing_eq
#print axioms theorem6_surplus
end SelectiveLookup.Thm6.AffineXor
