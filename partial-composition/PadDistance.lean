module
public import LinearGreedy
import all LinearGreedy

@[expose] public section
namespace PartialComposition.Secret.Linear.RecoveryBound
open Finset Greedy
open scoped Classical

private theorem weight_lt {m k d : ℕ} (hk : 128 * m ≤ k) (hp : 0 < k)
    (hd : 7 * k ≤ 11 * d) : 2 ^ k * 2 ^ m < (3 : ℕ) ^ d := by
  have h : ((2 : ℕ) ^ 129) ^ 11 < (3 ^ 7) ^ 128 := by decide
  by_contra! hle
  apply (Nat.pow_lt_pow_left h hp.ne').not_ge
  calc
    ((3 ^ 7) ^ 128) ^ k ≤ ((3 ^ d) ^ 128) ^ 11 := by
      simp only [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ ((2 ^ k * 2 ^ m) ^ 128) ^ 11 := Nat.pow_le_pow_left (Nat.pow_le_pow_left hle _) _
    _ ≤ ((2 ^ 129) ^ 11) ^ k := by
      simp only [← pow_add, ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Every nonempty parity is negative on strictly more than 4/11 of the columns. -/
theorem distance {m k : ℕ} (hk : 128 * m ≤ k) (hp : 0 < k) (v : Finset (Fin m))
    (hv : v.Nonempty) :
    4 * k / 11 + 1 ≤ #{i | (∏ j ∈ v, sgn (greedyColumns (Equiv.refl (Fin m)) k i j)) = -1} := by
  let H := greedyColumns (Equiv.refl (Fin m)) k
  let P (i : Fin k) := (∏ j ∈ v, sgn (H i j)) = -1
  have hsum : (∑ u ∈ rows (Fin m), ∏ i, factor u (H i)) ≤ 2 ^ k * (rows (Fin m)).card := by
    simpa [H, greedyColumns] using run_bound (Equiv.refl (Fin m)) k (fun _ => 1)
  have hcard : (rows (Fin m)).card ≤ 2 ^ m := by
    simpa only [rows, card_powerset, card_univ, Fintype.card_fin] using card_le_card
      (erase_subset (∅ : Finset (Fin m)) (univ : Finset (Fin m)).powerset)
  have hm : v ∈ rows (Fin m) := mem_erase.mpr ⟨hv.ne_empty, mem_powerset.mpr (subset_univ _)⟩
  have hprod : (∏ i, factor v (H i)) ≤ 2 ^ k * 2 ^ m :=
    (single_le_sum (f := fun u => ∏ i, factor u (H i)) (fun _ _ => Nat.zero_le _) hm).trans
      (hsum.trans (Nat.mul_le_mul_left _ hcard))
  have hval (i : Fin k) : factor v (H i) = if ¬ P i then 3 else 1 := by
    rw [factor_value, ite_not]
  simp only [hval, ← prod_filter, prod_const] at hprod
  change 4 * k / 11 + 1 ≤ #{i | P i}
  have hc := card_filter_add_card_filter_not (s := univ) P
  rw [card_univ, Fintype.card_fin] at hc
  change #{i | P i} + #{i | ¬ P i} = k at hc
  by_contra! h
  exact (weight_lt hk hp (d := #{i | ¬ P i}) (by omega)).not_ge hprod

#check distance
#print axioms distance
end PartialComposition.Secret.Linear.RecoveryBound
