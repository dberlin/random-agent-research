module

public import GcostRoster
public import RecoverCostDet
public import RecoverField

@[expose] public section

/-! Theorem 8: reject singular row families before solving a candidate system.
The scan uses the residual test from the projection solver. It never builds a
roster of subsets, and the only Gram solves are on already accepted rows. -/

namespace ThresholdCounting.Recover
open Counted Finset Gcost ProjectionGuard.GuardPanel

variable {m n b : ℕ}

/-- Extra structural charge per attempted row. With `w = m+n+2`, there are
at most `w` elimination steps plus a residual test. Each phase visits at most
`w²` cells, with a bounded number of reads of tables of at most `w²` cells
per visit. Reserve `64*w⁴` per step, including prefix conversion, membership
scans, traversal and the Boolean branch. Arithmetic and the rational zero
comparison are charged separately in `trial`. -/
def rejectIndex (m n : ℕ) := 64 * (m + n + 2)^5

/-- Scan right to left. A rejected tail bypasses the entire next test. -/
noncomputable def rejectScan (L : Fin m → Fin n → ℚ) : List (Fin m) → Counted Bool
  | [] => pure true
  | i :: is => do
    let ok ← rejectScan L is
    tick (rejectIndex m n)
    if ok then trial L is.toFinset i else pure false

theorem rejectScan_val (L : Fin m → Fin n → ℚ) (l : List (Fin m)) (nd : l.Nodup) :
    (rejectScan L l).val = true ↔ LinearIndependent ℝ (fun i : l.toFinset => realRows L i) := by
  induction l with
  | nil => simp [rejectScan]
  | cons i is ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp nd
    have hi : i ∉ is.toFinset := by simpa using hn
    simp only [rejectScan, bind_val]
    rw [List.toFinset_cons]
    split
    · next h => exact trial_val ((ih ht).mp h) hi
    · next h =>
      simp only [pure_val, Bool.false_eq_true, false_iff]
      intro ind
      apply h
      apply (ih ht).mpr
      exact ind.comp (fun j : ↥is.toFinset =>
        (⟨j.val, mem_insert_of_mem j.property⟩ : ↥(insert i is.toFinset)))
        (fun a b e => Subtype.ext (congrArg (fun t : ↥(insert i is.toFinset) => t.val) e))

/-- Enumerate every row once, charging construction of the index list. -/
noncomputable def crowIndependent (M : Matrix (Fin m) (Fin n) ℚ) : Counted Bool := do
  tick (m + 1)
  rejectScan M.row univ.toList

theorem crowIndependent_val (M : Matrix (Fin m) (Fin n) ℚ) :
    (crowIndependent M).val = true ↔ LinearIndependent ℚ M.row := by
  rw [crowIndependent, bind_val, rejectScan_val _ _ (nodup_toList _), toList_toFinset]
  rw [show LinearIndependent ℚ M.row ↔ LinearIndependent ℝ (realRows M.row) from
    ImplicitRecovery.col_independent_iff_real M.transpose]
  constructor
  · intro h
    exact h.comp (fun i => (⟨i, mem_univ i⟩ : ↥(univ : Finset (Fin m))))
      (fun _ _ e => congrArg Subtype.val e)
  · intro h
    exact h.comp Subtype.val Subtype.val_injective

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 500000 in
set_option maxHeartbeats 1500000 in
private theorem rejectTrial_poly {T : ℕ} (ht : 2 ≤ T) (hm : m ≤ T) (hn : n ≤ T) (hb : b ≤ T) :
    trialB b m n ≤ T^150 := by
  have : Fact (2 ≤ T) := ⟨ht⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw T 1 m 1 0 := ⟨by simpa using hm⟩
  have : Pw T 1 n 1 0 := ⟨by simpa using hn⟩
  have : Pw T 1 b 1 0 := ⟨by simpa using hb⟩
  have ha : allBits b m n ≤ T^45 := by
    unfold allBits etaBits nBits ucBits uBits gamB gvBits solveBits
    exact Pw.bound1 T _ ht (by decide)
  have : Pw T 1 (allBits b m n) 45 0 := ⟨by simpa using ha⟩
  have hs : stepBits b m n ≤ T^120 := by
    unfold stepBits stepUnit chg
    exact Pw.bound1 T _ ht (by decide)
  have : Pw T 1 (stepBits b m n) 120 0 := ⟨by simpa using hs⟩
  unfold trialB chg
  exact Pw.bound1 T _ ht (by decide)

theorem rejectScan_cost (L : Fin m → Fin n → ℚ) (h : ∀ i j, Fits (L i j) b)
    (l : List (Fin m)) (nd : l.Nodup) :
    (rejectScan L l).cost ≤ l.length * (rejectIndex m n + (b + m + n + 2)^150) := by
  induction l with
  | nil => simp [rejectScan]
  | cons i is ih =>
    have ht := (List.nodup_cons.mp nd).2
    rw [rejectScan, List.length_cons, Nat.succ_mul]
    refine bind_add_le _ _ (ih ht) ?_
    refine bind_add_le _ _ (tick_cost _).le ?_
    split
    · next ok =>
      have hc := trial_cost (i := i) h ((rejectScan_val L is ht).mp ok)
      rw [Fintype.card_fin, Fintype.card_fin] at hc
      exact hc.trans (rejectTrial_poly (by omega) (by omega) (by omega) (by omega))
    · exact Nat.zero_le _

/-- A fixed polynomial independent of the rank and of the point of rejection. -/
def rejectCost (b m n : ℕ) := m + 1 + m * (rejectIndex m n + (b + m + n + 2)^150)

theorem rejectCost_mono {b' m' n' : ℕ} (hb : b ≤ b') (hm : m ≤ m') (hn : n ≤ n') :
    rejectCost b m n ≤ rejectCost b' m' n' := by
  unfold rejectCost rejectIndex
  gcongr

theorem crowIndependent_cost (M : Matrix (Fin m) (Fin n) ℚ) (h : ∀ i j, Fits (M i j) b) :
    (crowIndependent M).cost ≤ rejectCost b m n := by
  unfold crowIndependent rejectCost
  refine bind_add_le _ _ (tick_cost _).le ?_
  simpa only [length_toList, card_univ, Fintype.card_fin] using
    rejectScan_cost M.row h univ.toList (nodup_toList _)

#print axioms crowIndependent_val
#print axioms crowIndependent_cost
#print axioms rejectCost_mono

end ThresholdCounting.Recover
