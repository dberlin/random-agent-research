module

public import GuardSparse2Explicit
public import GcostMainPoly

@[expose] public section

/-! Coefficient access and sign scans for the two-scale guard. The centre
uses one vector read per coordinate in enumeration order, with no exponentiation.
The small-parameter slack uses a separate constant term and one slot per row. -/

namespace ThresholdCounting.Gcost
open Finset Counted Polynomial ThresholdCounting.Guard7
open ThresholdCounting.ProjectionGuard ThresholdCounting.ProjectionGuard.GuardPanel
open ThresholdCounting.ProjectionGuard.Sparse2
noncomputable section

/-- Construct the window and scan it in increasing order. -/
def sparseScan (N : ℕ) (read : ℕ → Counted ℚ) : Counted Bool := do
  -- Range creation, traversal, coefficient cells and the final scan.
  tick (ProductPanel.lengthScan N + 3*N)
  let cs ← clistMap read (List.range N)
  csign cs

theorem sparseScan_val (N : ℕ) (read : ℕ → Counted ℚ) (P : ℚ[X])
    (h : ∀ n < N, (read n).val = P.coeff n) (hh : ∀ n, N ≤ n → P.coeff n = 0) :
    (sparseScan N read).val = polySign P := by
  have he : (List.range N).map (fun n => (read n).val) = (List.range N).map P.coeff :=
    List.map_congr_left fun n hn => h n (List.mem_range.mp hn)
  rw [sparseScan, bind_val, bind_val, clistMap_val, he, csign_polySign P N hh]

def sparseScanCost (N c g : ℕ) : ℕ := ProductPanel.lengthScan N + 3*N + (N * c + N * (2 * (4 * g + 5) ^ 2))

theorem sparseScan_cost {N c g : ℕ} (read : ℕ → Counted ℚ)
    (hc : ∀ n < N, (read n).cost ≤ c) (hg : ∀ n < N, Fits (read n).val g) :
    (sparseScan N read).cost ≤ sparseScanCost N c g := by
  rw [sparseScan, sparseScanCost]
  refine bind_add_le _ _ le_rfl ?_
  rw [bind_cost, clistMap_val]
  apply Nat.add_le_add
  · exact (clistMap_cost read (List.range N) (fun n h => hc n (List.mem_range.mp h))).trans
      (by rw [List.length_range])
  · refine le_trans (csign_cost _ (g := g) (fun x hx => ?_)) (by rw [List.length_map, List.length_range])
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hx
    exact hg n (List.mem_range.mp hn)

/-- One natural-number comparison in a coefficient window, including its upper endpoint. -/
def sparseIndexCost (m : ℕ) := (4*m + 5)^2

theorem sparseIndex_cost {i j m : ℕ} (hi : i ≤ m) (hj : j ≤ m) :
    opCost i j ≤ sparseIndexCost m :=
  opCost_le' (Fits.natLe hi) (Fits.natLe hj) le_rfl le_rfl

def centreReadCost (n : ℕ) := n + 1 + sparseIndexCost n

variable {D ι : Type} [Fintype D]

def centreRead (v : D → ℚ) (n : ℕ) : Counted ℚ := do
  tick (Fintype.card D + 1 + opCost n (Fintype.card D))
  pure (if h : n < Fintype.card D then v ((Fintype.equivFin D).symm ⟨n,h⟩) else 0)

theorem centreRead_val (v : D → ℚ) (n : ℕ) (hn : n < Fintype.card D) :
    (centreRead v n).val = (centreP v).coeff n := by
  classical
  let k := (Fintype.equivFin D).symm ⟨n,hn⟩
  have he : num k = n := by simp [num,k]
  rw [centreRead, bind_val, pure_val, dite_eq_left hn, centreP_coeff, Fintype.sum_eq_single k]
  · rw [ite_eq_left he.symm]
  · intro i hi
    exact ite_eq_right (fun h => hi (num_injective (h.symm.trans he.symm)))

def ccentre (v : D → ℚ) := sparseScan (Fintype.card D) (centreRead v)

theorem ccentre_val (v : D → ℚ) : (ccentre v).val = polySign (centreP v) :=
  sparseScan_val _ _ _ (centreRead_val v) (fun _ h => centreP_high v h)

theorem ccentre_cost {g : ℕ} (v : D → ℚ) (hv : ∀ k, Fits (v k) g) :
    (ccentre v).cost ≤ sparseScanCost (Fintype.card D) (centreReadCost (Fintype.card D)) g := by
  apply sparseScan_cost
  · intro n hn
    rw [centreRead, bind_cost, tick_cost, pure_cost, Nat.add_zero]
    exact Nat.add_le_add le_rfl (sparseIndex_cost hn.le le_rfl)
  · intro n hn
    rw [centreRead, bind_val, pure_val, dite_eq_left hn]
    exact hv _

variable [Fintype ι] [DecidableEq ι] {L : ι → D → ℚ}

/-- The singleton slot of the row itself has coefficient one when unselected;
selected slots carry the negated Gram solution, all other slots are zero. -/
theorem differenceP_posCoeff (E : ι → D → ℚ) (θ : ι → ℚ)
    (I : IndependentSet (realRows L)) (j : ι) (x : D → Bool) (n : ℕ) :
    (differenceP E θ I j x).coeff (n + 1) =
      (if n = num j then 1 else 0) -
        ∑ i : I.val, if n = num i.val then solve L I.val (crossQ I j) i else 0 := by
  simp only [differenceP, rhoP, coeff_sub, finsetSum_coeff, coeff_C_mul, coeff_C,
    Nat.succ_ne_zero, ite_false, zero_sub, coeff_X_pow, Nat.succ.injEq, mul_neg,
    mul_ite, mul_one, mul_zero, Finset.sum_neg_distrib]
  ring

theorem differenceP_high (E : ι → D → ℚ) (θ : ι → ℚ)
    (I : IndependentSet (realRows L)) (j : ι) (x : D → Bool) (n : ℕ)
    (hn : Fintype.card ι + 1 ≤ n) : (differenceP E θ I j x).coeff n = 0 := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [differenceP_posCoeff, ite_eq_right (by have := num_lt j; omega : m ≠ num j)]
  rw [Finset.sum_eq_zero, sub_zero]
  intro i _
  exact ite_eq_right (by have := num_lt i.val; omega : m ≠ num i.val)

end
end ThresholdCounting.Gcost
