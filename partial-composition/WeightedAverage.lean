module
public import WeightedComposition

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted
open Finset

/-- Mean sign of the parity outputs on an odd number of blocks. -/
def parityAverage (p k : ℕ) (x : Cube (Fin (2*p-1) × Fin k)) : ℝ :=
  (∑ i : Fin (2*p-1), sgn (parityBit k (fun j => x (i,j)))) / ((2*p-1 : ℕ) : ℝ)

theorem abs_parityAverage_le_one {p k : ℕ} (hp : 0 < p)
    (x : Cube (Fin (2*p-1) × Fin k)) : |parityAverage p k x| ≤ 1 := by
  have hn : 0 < ((2*p-1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2*p-1 by omega)
  rw [parityAverage, abs_div, abs_of_pos hn, div_le_iff₀ hn, one_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp [abs_sgn]

theorem deg_parityAverage (p k : ℕ) : Deg bit k (parityAverage p k) := by
  unfold parityAverage
  apply Deg.div
  apply Deg.sum
  intro i _
  simp only [sgn_parityBit]
  simpa only [card_univ, Fintype.card_fin] using!
    Deg.prod (x := bit) univ (fun j : Fin k => bit (i,j)) (fun _ _ => Deg.var _)

private theorem sum_sgn_sites {n : ℕ} (s : Cube (Fin n)) :
    (∑ i, sgn (s i)) = 2 * ((sites s).card : ℝ) - n := by
  have e (b : Bool) : sgn b = 2 * (if b then 1 else 0) - 1 := by
    cases b <;> norm_num [sgn]
  simp only [e, sum_sub_distrib, ← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul,
    mul_one, card_univ, Fintype.card_fin, sites]

/-- On the two central layers the majority sign wins by exactly one vote. -/
theorem sgn_mul_parityAverage {p k : ℕ} (hp : 0 < p)
    (x : Cube (Fin (2*p-1) × Fin k)) (b : Bool)
    (h : twoLayers (2*p-1) (p-1) p false (fun i => parityBit k (fun j => x (i,j))) = some b) :
    sgn b * parityAverage p k x = 1 / ((2*p-1 : ℕ) : ℝ) := by
  let s : Cube (Fin (2*p-1)) := fun i => parityBit k (fun j => x (i,j))
  change twoLayers (2*p-1) (p-1) p false s = some b at h
  change sgn b * ((∑ i, sgn (s i)) / _) = _
  rw [← mul_div_assoc, sum_sgn_sites]
  congr 1
  rw [Nat.cast_sub (by omega : 1 ≤ 2*p), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  unfold twoLayers at h
  split at h
  · rename_i low
    rw [← Option.some.inj h, low, Nat.cast_sub hp, Nat.cast_one]
    norm_num [sgn]
    ring
  · split at h
    · rename_i high
      rw [← Option.some.inj h, high]
      norm_num [sgn]
    · contradiction

#check abs_parityAverage_le_one
#print axioms abs_parityAverage_le_one
#check deg_parityAverage
#print axioms deg_parityAverage
#check sgn_mul_parityAverage
#print axioms sgn_mul_parityAverage
end PartialComposition.Weighted
