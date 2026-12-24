module

public import PairKernel

@[expose] public section
noncomputable section
namespace SliceCore.Block.FullPair
open Classical Module

/-- Group the indices into blocks of length `2*q`. Throughout block `j` the
term `j * w c` costs at most half the rank. -/
private theorem rank_sum_blocks {q : ℕ} (hq : 0 < q) (r w u v : ℕ → ℕ)
    (hw : ∀ c, c * w c ≤ q * r c)
    (hr : ∀ c j, r c ≤ j * w c + u j + v j) (n : ℕ) :
    ∑ c ∈ Finset.range (n * (2 * q)), r c ≤
      4 * q * (∑ j ∈ Finset.range n, (u j + v j)) := by
  induction n with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, mul_add]
    refine Nat.add_le_add ih ?_
    calc
      _ ≤ ∑ _i ∈ Finset.range (2 * q), 2 * (u j + v j) := by
        refine Finset.sum_le_sum fun i _ => ?_
        let c := j * (2 * q) + i
        have half : 2 * (j * w c) ≤ r c := by
          apply Nat.le_of_mul_le_mul_left _ hq
          calc
            q * (2 * (j * w c)) = j * (2 * q) * w c := by ring
            _ ≤ c * w c := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
            _ ≤ q * r c := hw c
        change r c ≤ _
        have := hr c j
        omega
      _ = _ := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring

/-- A uniform bound on every finite prefix, with a separate budget `m` for
rows and columns. No finite support assumption on the sequences is needed. -/
theorem rank_sum_le {q m : ℕ} (hq : 0 < q) (r w u v : ℕ → ℕ)
    (hw : ∀ c, c * w c ≤ q * r c)
    (hr : ∀ c j, r c ≤ j * w c + u j + v j)
    (hu : ∀ n, ∑ j ∈ Finset.range n, u j ≤ m)
    (hv : ∀ n, ∑ j ∈ Finset.range n, v j ≤ m) (n : ℕ) :
    ∑ c ∈ Finset.range n, r c ≤ 8 * q * m := by
  calc
    _ ≤ ∑ c ∈ Finset.range (n * (2 * q)), r c :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_mul_of_pos_right n (by omega)))
    _ ≤ _ := rank_sum_blocks hq r w u v hw hr n
    _ ≤ 4 * q * (m + m) := by
      rw [Finset.sum_add_distrib]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add (hu n) (hv n))
    _ = _ := by ring

/-- Theorem 16, numerical tail bound. The two pointwise estimates are
required only above `q`, not on the omitted prefix. -/
theorem rank_tail_sum_le {q m : ℕ} (hq : 0 < q) (r w u v : ℕ → ℕ)
    (hw : ∀ c, q < c → c * w c ≤ q * r c)
    (hr : ∀ c, q < c → ∀ j, r c ≤ j * w c + u j + v j)
    (hu : ∀ n, ∑ j ∈ Finset.range n, u j ≤ m)
    (hv : ∀ n, ∑ j ∈ Finset.range n, v j ≤ m) (n : ℕ) :
    ∑ c ∈ Finset.range n with q < c, r c ≤ 8 * q * m := by
  rw [Finset.sum_filter]
  refine rank_sum_le hq _ (fun c => if q < c then w c else 0) u v ?_ ?_ hu hv n
  · intro c
    by_cases h : q < c
    · simpa only [ite_eq_left h] using hw c h
    · simp [h]
  · intro c j
    by_cases hc : q < c
    · simpa only [ite_eq_left hc] using hr c hc j
    · simp [hc]

/-- Fiber `j + 1` in one of the paper's one-based grid coordinates. -/
def gridFiber (J : Finset (ℕ × ℕ)) (axis : ℕ × ℕ → ℕ) (j : ℕ) : ℕ :=
  (J.filter fun p => axis p = j + 1).card

theorem gridFiber_sum_le (J : Finset (ℕ × ℕ)) (axis : ℕ × ℕ → ℕ) (n : ℕ) :
    ∑ j ∈ Finset.range n, gridFiber J axis j ≤ J.card := by
  have h := Finset.sum_card_fiberwise_eq_card_filter J (Finset.range (n + 1)) axis
  rw [Finset.sum_range_succ'] at h
  exact (Nat.le_add_right _ _).trans (h.le.trans (Finset.card_filter_le _ _))

/-- Theorem 16 with the actual row and column counts of a finite support. -/
theorem rank_tail_sum_of_grid {q : ℕ} (hq : 0 < q) (J : Finset (ℕ × ℕ))
    (hJ : J.card ≤ q) (r w : ℕ → ℕ)
    (hw : ∀ c, q < c → c * w c ≤ q * r c)
    (hr : ∀ c, q < c → ∀ j, r c ≤ j * w c + gridFiber J Prod.fst j + gridFiber J Prod.snd j)
    (n : ℕ) : ∑ c ∈ Finset.range n with q < c, r c ≤ 8 * q * q := by
  exact (rank_tail_sum_le hq r w _ _ hw hr (gridFiber_sum_le J Prod.fst)
    (gridFiber_sum_le J Prod.snd) n).trans (Nat.mul_le_mul_left _ hJ)

#check rank_sum_le
#print axioms rank_sum_le
#check rank_tail_sum_le
#print axioms rank_tail_sum_le
#check gridFiber_sum_le
#print axioms gridFiber_sum_le
#check rank_tail_sum_of_grid
#print axioms rank_tail_sum_of_grid
end SliceCore.Block.FullPair
