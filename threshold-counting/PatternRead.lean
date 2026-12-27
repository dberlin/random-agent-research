module

public import FamiliesClock

@[expose] public section
namespace ThresholdCounting.Families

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
