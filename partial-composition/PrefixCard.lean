module
public import PrefixRank

@[expose] public section
namespace PartialComposition.Secret.Linear.PrefixRank

variable {A : Type} [DecidableEq A] {read : ℕ → A} {step : ℕ → A → A}
  {C : ℕ → A → ℕ} {k : ℕ}

private theorem count_sum (split : Split read step k) (h : Counts (read 0) step C) (s : A) :
    C k s = ∑ i ∈ Finset.range (2^k), if read i = s then 1 else 0 := by
  induction k generalizing s with
  | zero => rw [h.1, pow_zero, Finset.sum_range_one]
  | succ j ih =>
    have low : Split read step j := fun l hl => split l (Nat.lt_succ_of_lt hl)
    rw [h.2, ih low s, ih low (step j s), pow_succ, Nat.mul_two, Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [split j (Nat.lt_succ_self j) i (Finset.mem_range.mp hi) s]

/-- The recurrence counts precisely the indices carrying each label. -/
theorem count_spec (split : Split read step k) (h : Counts (read 0) step C) (s : A) :
    C k s = Fintype.card {i : Fin (2^k) // read i.val = s} := by
  rw [count_sum split h, Fintype.card_subtype,
    ← Fin.sum_univ_eq_sum_range (fun i => if read i = s then 1 else 0) (2^k)]
  simp

#check count_spec
#print axioms count_spec

end PartialComposition.Secret.Linear.PrefixRank
