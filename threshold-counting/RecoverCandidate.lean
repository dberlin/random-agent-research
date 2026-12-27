module

public import GcostMainSolve
public import RecoverCostDet

@[expose] public section

/-!
# Polynomial work for one nonsingular recovery candidate

Use the duals of *all* the rows. If these are stored as rows of `D`, then
`A * Dᵀ = 1`, so only a matrix-vector product remains. Neither the algorithm
nor the clock evaluates a determinant. The caller filters singular systems.
-/

namespace ThresholdCounting.Recover
open Counted Finset Matrix Gcost

variable {n B : ℕ}

/-- Additional table and traversal charges for `gsolve`. Charge the index list,
then at each extension reserve a full square scan for each of the nine phases
of `gstep`. A dot-product phase has at most `n` products of length `n`; an
update phase has at most `n²` cells. Each inner visit gets eight full-table
scans for its operands, prefix membership and index/list traffic, including
setup and row boundaries in the extra row and column. The solver's own clock
still charges all arithmetic and stores. -/
def candidateAccess (n : ℕ) : ℕ :=
  n + n * (9 * ((n + 1) ^ 2 * (8 * (n + 1) ^ 2)))

/-- One term of an output coordinate: visit the index, read the dual table
and the response vector, and multiply the two reduced rationals. -/
def dualTerm (D : Fin n → Fin n → ℚ) (f : Fin n → ℚ) (k i : Fin n) : Counted ℚ := do
  tick (1 + n * n + n)
  cmul (D i k) (f i)

/-- One elimination, then one stored response-weighted sum per coordinate. -/
noncomputable def csolveCandidate (A : Matrix (Fin n) (Fin n) ℚ) (f : Fin n → ℚ) :
    Counted (Fin n → ℚ) := do
  tick (candidateAccess n)
  let st ← gsolve A.row (List.finRange n)
  cvec fun k => csumFin (dualTerm st.1 f k) univ

private theorem candidate_independent {A : Matrix (Fin n) (Fin n) ℚ} (hd : A.det ≠ 0) :
    LinearIndependent ℚ (fun j : ↥(List.finRange n).toFinset => A.row j.val) := by
  have h : LinearIndependent ℚ A.row :=
    linearIndependent_row_iff_isUnit.mpr (A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hd))
  exact h.comp Subtype.val Subtype.val_injective

/-- The transposed table of dual vectors is a right inverse. This also works
for the empty list of rows, without a positivity assumption on `n`. -/
theorem csolveCandidate_mulVec (A : Matrix (Fin n) (Fin n) ℚ) (f : Fin n → ℚ)
    (hd : A.det ≠ 0) : A *ᵥ (csolveCandidate A f).val = f := by
  let D : Matrix (Fin n) (Fin n) ℚ := (gsolve A.row (List.finRange n)).val.1
  have hv : (csolveCandidate A f).val = Dᵀ *ᵥ f := by
    funext k
    change (csumFin (dualTerm D f k) univ).val = _
    rw [csumFin_val]
    rfl
  have h := gsolve_inv (L := A.row) _ (List.nodup_finRange n) (candidate_independent hd)
  have hD : A * Dᵀ = 1 := by
    ext i j
    rw [Matrix.one_apply]
    refine (h.dual j (by simp) i (by simp)).trans ?_
    simp only [eq_comm (a := i) (b := j)]
  rw [hv, mulVec_mulVec, hD, one_mulVec]

/-- A bound on both components of the reduced answer, in binary exponents. -/
def candidateBits (n B : ℕ) : ℕ := (gvBits B n n + B + 1) * n

/-- Traversal, elimination, and the final `n` sums, including reads and stores. -/
def candidateCost (n B : ℕ) : ℕ :=
  candidateAccess n + (n * stepBits B n n +
    n * (sumB n (1 + n * n + n + (2 * (gvBits B n n + 1) + 2 * (B + 1) + 1) ^ 2)
      (gvBits B n n + B) + 1))

theorem candidateBits_mono {n' B' : ℕ} (hn : n ≤ n') (hB : B ≤ B') :
    candidateBits n B ≤ candidateBits n' B' := by
  unfold candidateBits gvBits solveBits
  gcongr

theorem candidateCost_mono {n' B' : ℕ} (hn : n ≤ n') (hB : B ≤ B') :
    candidateCost n B ≤ candidateCost n' B' := by
  have hg : gvBits B n n ≤ gvBits B' n' n' := by unfold gvBits solveBits; gcongr
  have hs := solveBits_mono hB hn hn
  have hu : uBits B n n ≤ uBits B' n' n' := by unfold uBits gamB; gcongr
  have ha : allBits B n n ≤ allBits B' n' n' := by
    unfold allBits etaBits nBits ucBits gamB
    gcongr
  have ht : stepBits B n n ≤ stepBits B' n' n' := by
    unfold stepBits stepUnit chg
    gcongr
  unfold candidateCost candidateAccess sumB
  gcongr

/-- A single candidate's equation, charged work and output sizes. -/
theorem csolveCandidate_spec {A : Matrix (Fin n) (Fin n) ℚ} {f : Fin n → ℚ}
    (hd : A.det ≠ 0) (hA : ∀ i j, Fits (A i j) B) (hf : ∀ i, Fits (f i) B) :
    A *ᵥ (csolveCandidate A f).val = f ∧
    (csolveCandidate A f).cost ≤ candidateCost n B ∧
    ∀ i, Fits ((csolveCandidate A f).val i) (candidateBits n B) := by
  have hi := candidate_independent hd
  have hc := gsolve_cost (L := A.row) hA _ (List.nodup_finRange n) hi
  have hg := (gsolve_fits (L := A.row) _ (List.nodup_finRange n) hi hA).2
  simp only [List.length_finRange, Fintype.card_fin] at hc hg
  let D := (gsolve A.row (List.finRange n)).val.1
  have hm (k i : Fin n) : Fits (dualTerm D f k i).val (gvBits B n n + B) :=
    (hg i k).mul (hf i)
  refine ⟨csolveCandidate_mulVec A f hd, ?_, ?_⟩
  · simp only [csolveCandidate, bind_cost, tick_cost, candidateCost]
    refine Nat.add_le_add le_rfl (Nat.add_le_add hc (cvec_cost _ fun k => ?_))
    refine csumFin_cost _ _ (fun i _ => ?_) (fun i _ => hm k i) (by simp)
    exact Nat.add_le_add_left (opCost_le (hg i k) (hf i)) _
  · intro k
    apply (csumFin_fits (dualTerm D f k) univ (fun i _ => hm k i)).mono
    simp [candidateBits]

set_option synthInstance.maxSize 4096 in
/-- Absolute exponents, independent of rank and of the fitting stage. -/
theorem candidate_poly {T : ℕ} (ht : 2 ≤ T) (hn : n ≤ T) (hb : B ≤ T) :
    candidateCost n B ≤ T ^ 128 ∧ candidateBits n B ≤ T ^ 16 := by
  have : Fact (2 ≤ T) := ⟨ht⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw T 1 n 1 0 := ⟨by simpa using hn⟩
  have : Pw T 1 B 1 0 := ⟨by simpa using hb⟩
  have hg : gvBits B n n ≤ T ^ 12 := by
    unfold gvBits solveBits
    exact Pw.bound1 T _ ht (by decide)
  have : Pw T 1 (gvBits B n n) 12 0 := ⟨by simpa using hg⟩
  have ha : allBits B n n ≤ T ^ 45 := by
    unfold allBits etaBits nBits ucBits uBits gamB solveBits
    exact Pw.bound1 T _ ht (by decide)
  have : Pw T 1 (allBits B n n) 45 0 := ⟨by simpa using ha⟩
  have hs : stepBits B n n ≤ T ^ 120 := by
    unfold stepBits stepUnit chg
    exact Pw.bound1 T _ ht (by decide)
  have : Pw T 1 (stepBits B n n) 120 0 := ⟨by simpa using hs⟩
  constructor
  · unfold candidateCost candidateAccess sumB
    exact Pw.bound1 T _ ht (by decide)
  · unfold candidateBits
    exact Pw.bound1 T _ ht (by decide)

/-- In particular, the clock and the actual binary lengths of the reduced
answers are polynomial in the dimension plus the entry bound. -/
theorem csolveCandidate_polynomial {A : Matrix (Fin n) (Fin n) ℚ} {f : Fin n → ℚ}
    (hd : A.det ≠ 0) (hA : ∀ i j, Fits (A i j) B) (hf : ∀ i, Fits (f i) B) :
    A *ᵥ (csolveCandidate A f).val = f ∧
    (csolveCandidate A f).cost ≤ (n + B + 2) ^ 128 ∧
    ∀ i, scalarBits ((csolveCandidate A f).val i) ≤ 2 * ((n + B + 2) ^ 16 + 1) := by
  obtain ⟨he, hc, hs⟩ := csolveCandidate_spec hd hA hf
  have hp := candidate_poly (n := n) (B := B) (T := n + B + 2) (by omega) (by omega) (by omega)
  exact ⟨he, hc.trans hp.1, fun i => ((hs i).mono hp.2).bits⟩

#print axioms csolveCandidate_mulVec
#print axioms candidateCost_mono
#print axioms candidateBits_mono
#print axioms csolveCandidate_spec
#print axioms candidate_poly
#print axioms csolveCandidate_polynomial

end ThresholdCounting.Recover
