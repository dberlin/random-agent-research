import Mathlib
import BlockFn
import Upper
import Local
import Standard
import BlockLower
import HeadlineLocal

/-!
# Depth three versus depth four

The block function `blockFnN 2 N` needs `Ω(N² / log N)` wires in strictly layered circuits of
three layers of nonzero `MOD_6` gates, and has such circuits of four layers with at most `27 N`
wires.  Both statements use the same gate convention (`ModLayer`): wires are counted with
multiplicity and wires from the constant one are counted.
-/

namespace DepthThree

/-- Standard strictly layered circuits of three layers of nonzero `MOD_m` gates computing the
block function on `N` bits have `Ω(N² / log N)` wires. -/
theorem block_lower_standard (m : ℕ) (hm : 2 ≤ m) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ C : Circuit3 m (Fin N),
      (∀ y, C.out y = blockFnN 2 N y) →
        c * (N : ℝ) ^ 2 / Real.logb 2 N ≤ (C.wires : ℝ) := by
  obtain ⟨c, hc, N₀, h⟩ := block_lower m hm 1 le_rfl
  refine ⟨c, hc, N₀, fun N hN C hC => ?_⟩
  obtain ⟨Γ, hloc, hw, hout⟩ := C.exists_toG
  have h1 := h N hN Γ hloc (fun y => (hout y).trans (hC y))
  have h2 : (Γ.wires : ℝ) ≤ (C.wires : ℝ) := by exact_mod_cast hw
  exact h1.trans h2

/-- **Depth three versus depth four.**  For the block function on `N` bits: every strictly
layered circuit of three layers of nonzero `MOD_6` gates has at least `c N² / log₂ N` wires,
while four layers suffice with `27 N` wires. -/
theorem separation :
    (∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ C : Circuit3 6 (Fin N),
        (∀ y, C.out y = blockFnN 2 N y) →
          c * (N : ℝ) ^ 2 / Real.logb 2 N ≤ (C.wires : ℝ)) ∧
    (∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ C : Circuit4 6 (Fin N),
        (∀ y, C.out y = blockFnN 2 N y) ∧ C.wires ≤ 27 * N) :=
  ⟨block_lower_standard 6 (by norm_num), upper_bound⟩

/-- The nearly quadratic bound of `headline_local` for the model of `Model.lean` (single-letter
input wires), as a special case. -/
theorem headline_of_local (m : ℕ) (hm : 2 ≤ m) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ f : alternatingGroup (Fin 5) → Bool,
      (∃ g g', f g ≠ f g') → ∀ Γ : Circuit m n (alternatingGroup (Fin 5)), Γ.Computes f →
        c * (n : ℝ) ^ 2 / (Real.logb 2 n) ^ alpha ≤ (Γ.wires : ℝ) := by
  obtain ⟨c, hc, n₀, h⟩ := headline_local m hm 1 le_rfl
  refine ⟨c, hc, n₀, fun n hn f hf Γ hΓ => ?_⟩
  have h1 := h n hn f hf Γ.toG Γ.toG_local (fun w => (Γ.toG_out w).trans (hΓ w))
  rwa [Γ.toG_wires] at h1

end DepthThree

#print axioms DepthThree.engine
#print axioms DepthThree.local_core
#print axioms DepthThree.headline_local
#print axioms DepthThree.headline_hom
#print axioms DepthThree.block_lower
#print axioms DepthThree.upper_bound
#print axioms DepthThree.separation
