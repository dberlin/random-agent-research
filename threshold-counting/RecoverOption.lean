module

public import RecoverCandidate
public import RecoverReject

@[expose] public section

/-!
# A charged partial solver for the recovery search

Check independence before calling the full-row solver. In particular a
singular system is rejected even when its response is consistent. The Cramer
identities below compare results only; the charged code uses elimination.
-/

namespace ThresholdCounting.Recover
open Counted Matrix

variable {n B : ℕ}

/-- The test and branch are paid even when there is no solution to store. -/
noncomputable def csolveOption (A : Matrix (Fin n) (Fin n) ℚ) (f : Fin n → ℚ) :
    Counted (Option (Fin n → ℚ)) := do
  let ok ← crowIndependent A
  tick 1
  if ok then
    let x ← csolveCandidate A f
    pure (some x)
  else pure none

theorem rowTest_iff (A : Matrix (Fin n) (Fin n) ℚ) :
    (crowIndependent A).val = true ↔ A.det ≠ 0 := by
  rw [crowIndependent_val, linearIndependent_row_iff_isUnit, isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero]

theorem csolveOption_of_det_ne (A : Matrix (Fin n) (Fin n) ℚ) (f : Fin n → ℚ)
    (hd : A.det ≠ 0) : (csolveOption A f).val = some (csolveCandidate A f).val := by
  simp only [csolveOption, bind_val, (rowTest_iff A).mpr hd, ite_true, pure_val]

/-- Exact rejection criterion, valid also for the empty matrix. -/
theorem csolveOption_none_iff (A : Matrix (Fin n) (Fin n) ℚ) (f : Fin n → ℚ) :
    (csolveOption A f).val = none ↔ A.det = 0 := by
  simp only [csolveOption, bind_val, rowTest_iff]
  by_cases hd : A.det = 0 <;> simp [hd]

theorem csolveOption_some_iff (A : Matrix (Fin n) (Fin n) ℚ) (f x : Fin n → ℚ) :
    (csolveOption A f).val = some x ↔ A.det ≠ 0 ∧ A *ᵥ x = f := by
  by_cases hd : A.det = 0
  · rw [(csolveOption_none_iff A f).mpr hd]
    simp [hd]
  rw [csolveOption_of_det_ne A f hd, Option.some.injEq]
  constructor
  · rintro rfl
    exact ⟨hd, csolveCandidate_mulVec A f hd⟩
  · rintro ⟨_, hx⟩
    apply mulVec_injective_iff_isUnit.mpr (A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hd))
    exact (csolveCandidate_mulVec A f hd).trans hx.symm

/-- The same singularity branch and normalized Cramer expression as in
`ImplicitRecovery.walkCandidate`, before testing the residual. -/
theorem csolveOption_val (A : Matrix (Fin n) (Fin n) ℚ) (f : Fin n → ℚ) :
    (csolveOption A f).val = if A.det = 0 then none else some (A.det⁻¹ • A.cramer f) := by
  split
  · next hd => exact (csolveOption_none_iff A f).mpr hd
  · next hd =>
    refine (csolveOption_some_iff A f _).mpr ⟨hd, ?_⟩
    rw [mulVec_smul, mulVec_cramer, inv_smul_smul₀ hd]

/-- Cramer numerators: one expansion of the table with one column replaced. -/
def ccramer (B : Matrix (Fin n) (Fin n) ℚ) (b : Fin n → ℚ) : Counted (Fin n → ℚ) :=
  cvec fun k => do
    tick (n * n)
    cdet (n * n + n) n (B.updateCol k b)

lemma ccramer_val (B : Matrix (Fin n) (Fin n) ℚ) (b : Fin n → ℚ) : (ccramer B b).val = B.cramer b := by
  funext k
  simp only [ccramer, cvec_val, bind_val, cdet_val, cramer_apply]

/-- Agreement with the reference numerator table and coordinate divisions.
The walk uses elimination, not this expansion. -/
theorem csolveOption_ccramer (A : Matrix (Fin n) (Fin n) ℚ) (f : Fin n → ℚ) :
    (csolveOption A f).val = if A.det = 0 then none else
      some (cvec fun k => cdiv ((ccramer A f).val k) A.det).val := by
  rw [csolveOption_val, ccramer_val]
  split
  · rfl
  · apply congrArg some
    funext k
    simp only [Pi.smul_apply, smul_eq_mul, cvec_val, cdiv_val, div_eq_mul_inv]
    exact mul_comm _ _

/-- In particular the zero-dimensional problem succeeds, rather than hitting
an empty-list rejection case. -/
theorem csolveOption_empty (A : Matrix (Fin 0) (Fin 0) ℚ) (f : Fin 0 → ℚ) :
    (csolveOption A f).val = some f := by
  exact (csolveOption_some_iff A f f).mpr ⟨by simp, Subsingleton.elim _ _⟩

/-- A uniform work bound for both branches. -/
def optionSolveCost (n B : ℕ) : ℕ := rejectCost B n n + (1 + candidateCost n B)

theorem optionSolveCost_mono {n' B' : ℕ} (hn : n ≤ n') (hB : B ≤ B') :
    optionSolveCost n B ≤ optionSolveCost n' B' :=
  Nat.add_le_add (rejectCost_mono hB hn hn) (Nat.add_le_add_left (candidateCost_mono hn hB) 1)

variable {A : Matrix (Fin n) (Fin n) ℚ} {f x : Fin n → ℚ}

/-- Rejection never looks at the response and needs no response size bound. -/
theorem csolveOption_reject_cost (hd : A.det = 0) (hA : ∀ i j, Fits (A i j) B) :
    (csolveOption A f).cost ≤ rejectCost B n n + 1 := by
  have h : (crowIndependent A).val ≠ true := fun h => (rowTest_iff A).mp h hd
  simp only [csolveOption, bind_cost, tick_cost, ite_eq_right h, pure_cost, add_zero]
  exact Nat.add_le_add_right (crowIndependent_cost A hA) 1

theorem csolveOption_cost (hA : ∀ i j, Fits (A i j) B) (hf : ∀ i, Fits (f i) B) :
    (csolveOption A f).cost ≤ optionSolveCost n B := by
  simp only [csolveOption, bind_cost, tick_cost, optionSolveCost]
  refine Nat.add_le_add (crowIndependent_cost A hA) (Nat.add_le_add_left ?_ 1)
  split
  · next h =>
    simp only [bind_cost, pure_cost, add_zero]
    exact (csolveCandidate_spec ((rowTest_iff A).mp h) hA hf).2.1
  · exact Nat.zero_le _

theorem csolveOption_fits (hA : ∀ i j, Fits (A i j) B) (hf : ∀ i, Fits (f i) B)
    (hx : (csolveOption A f).val = some x) : ∀ i, Fits (x i) (candidateBits n B) := by
  have hd := ((csolveOption_some_iff A f x).mp hx).1
  rw [csolveOption_of_det_ne A f hd, Option.some.injEq] at hx
  subst x
  exact (csolveCandidate_spec hd hA hf).2.2

/-- Absolute polynomial exponent in row count plus column count plus input
height, including the scan on unsuccessful candidates. -/
theorem optionSolveCost_poly {T : ℕ} (h : B + n + n + 2 ≤ T) : optionSolveCost n B ≤ T ^ 155 := by
  have ht : 2 ≤ T := by omega
  have hn : n ≤ T := by omega
  have hc := (candidate_poly ht hn (show B ≤ T by omega)).1
  have : Fact (2 ≤ T) := ⟨ht⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw T 1 n 1 0 := ⟨by simpa using hn⟩
  have : Pw T 1 (B + n + n + 2) 1 0 := ⟨by simpa using h⟩
  have : Pw T 1 (candidateCost n B) 128 0 := ⟨by simpa using hc⟩
  unfold optionSolveCost rejectCost rejectIndex
  exact Pw.bound1 T _ ht (by decide)

theorem csolveOption_polynomial (hA : ∀ i j, Fits (A i j) B) (hf : ∀ i, Fits (f i) B) :
    (csolveOption A f).cost ≤ (B + n + n + 2) ^ 155 ∧
    ((csolveOption A f).val = none ↔ A.det = 0) ∧
    ∀ y, (csolveOption A f).val = some y →
      A *ᵥ y = f ∧ ∀ i, scalarBits (y i) ≤ 2 * ((B + n + n + 2) ^ 16 + 1) := by
  refine ⟨(csolveOption_cost hA hf).trans (optionSolveCost_poly le_rfl),
    csolveOption_none_iff A f, fun y hy => ⟨((csolveOption_some_iff A f y).mp hy).2, ?_⟩⟩
  have hp := candidate_poly (n := n) (B := B) (T := B + n + n + 2) (by omega) (by omega) (by omega)
  exact fun i => ((csolveOption_fits hA hf hy i).mono hp.2).bits

theorem rejectCost_square_poly {T : ℕ} (h : B + n + n + 2 ≤ T) : rejectCost B n n ≤ T ^ 155 :=
  (Nat.le_add_right _ _).trans (optionSolveCost_poly h)

#print axioms rowTest_iff
#print axioms rejectCost_square_poly
#print axioms csolveOption_of_det_ne
#print axioms csolveOption_none_iff
#print axioms csolveOption_some_iff
#print axioms csolveOption_val
#print axioms csolveOption_ccramer
#print axioms csolveOption_empty
#print axioms optionSolveCost_mono
#print axioms csolveOption_reject_cost
#print axioms csolveOption_cost
#print axioms csolveOption_fits
#print axioms optionSolveCost_poly
#print axioms csolveOption_polynomial

end ThresholdCounting.Recover
