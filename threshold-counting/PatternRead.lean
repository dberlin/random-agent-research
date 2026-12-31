module

public import FamiliesClock

@[expose] public section
namespace ThresholdCounting.Families

/-- Fetch a stored row, then scan both Boolean vectors. A list traversal
already supplies the row, so its caller takes `m = 0`. -/
abbrev patternReads (m k : ℕ) := m + 1 + k * (2 * k + 3)

theorem patternReads_le (m : ℕ) {k K : ℕ} (hk : k ≤ K) :
    patternReads m k ≤ patternReads m K :=
  Nat.add_le_add_left (Nat.mul_le_mul hk (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hk) 3)) _

/-- The stored pattern count divided by the length equals the frequency on
original words. This also holds for the empty list, with both sides zero. -/
theorem pattern_read {I P : Type} {A : I → Type} [DecidableEq P] {m : ℕ}
    (D : Fin m → Word A) (f : Word A → P) (a : Fin m → P) (o : P)
    (ha : ∀ j, a j = f (D j)) :
    ((((List.finRange m).map fun j => if a j = o then 1 else 0).sum : ℕ) : ℚ) / m =
      eventFrequency D (fun x => decide (f x = o)) := by
  rw [← List.ofFn_eq_map, List.sum_ofFn, Nat.cast_sum, Finset.sum_div, eventFrequency]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : f (D j) = o <;> simp [ha, h, one_div]

end ThresholdCounting.Families
