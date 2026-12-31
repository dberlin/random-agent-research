module

public import RecoverCostMain
public import RecoverHeight

/-! First-stage bit lengths depend on the sampled minor of the original input,
not on the expanded normal equations. No orientation or distance promise is used. -/

@[expose] public section
namespace ThresholdCounting.Recover
open Finset Matrix ImplicitRecovery

variable {s v t N : ℕ}

/-- Height budget for one coordinate of a fit on `t` selected columns. -/
def sampleBits (t N : ℕ) := 2 * ((Nat.log 2 (t+1) + 1 + (N+N)) * t + 1)

private theorem normal_minor {n : ℕ} (hn : n = t)
    (W : Matrix (Fin s) (Fin v) ℚ) (I : Fin n → Fin s) (J : Fin t → Fin v)
    (j : Fin v) (x : Fin t → ℚ) (hw : ∑ i, ∑ l, heightBits (W i l) ≤ N)
    (hx : (csolveOption ((W.submatrix I J)ᵀ * W.submatrix I J)
      ((W.submatrix I J)ᵀ *ᵥ (W.col j ∘ I))).val = some x) :
    (∀ k, scalarBits (x k) ≤ sampleBits t N) ∧
    ∀ i, scalarBits (∑ k, W i (J k) * x k) ≤
      2 * ((Nat.log 2 (t+1) + 1 + (N+N)) * (t+1) + 1) := by
  subst n
  let A := W.submatrix I J
  obtain ⟨hd, he⟩ := (csolveOption_some_iff _ _ _).mp hx
  change (Aᵀ * A).det ≠ 0 at hd
  change (Aᵀ * A) *ᵥ x = Aᵀ *ᵥ (W.col j ∘ I) at he
  rw [det_mul] at hd
  have ha : A.det ≠ 0 := fun h => hd (by rw [h, mul_zero])
  have hat : Aᵀ.det ≠ 0 := by rwa [det_transpose]
  have inj := mulVec_injective_iff_isUnit.mpr
    (Aᵀ.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hat))
  have hs : A *ᵥ x = W.col j ∘ I := inj (by rw [mulVec_mulVec]; exact he)
  exact ⟨fun k => (minor_heights W I J (I k) j x ha hs hw).1 k,
    fun i => (minor_heights W I J i j x ha hs hw).2⟩

variable {W : Matrix (Fin s) (Fin v) ℚ} {J : List (Fin v)} {j : Fin v}
  {x : Fin J.length → ℚ}

/-- The very solve called by `cwalkCandidate`, before `cpass`. This includes
solutions rejected by the full residual scan or a later sparsity test. -/
theorem sampled_solution_height (hw : ∑ i, ∑ l, scalarBits (W i l) ≤ N)
    {I : Fin (Fintype.card (Fin J.length)) → Fin s}
    (hx : (csolveOption (cgram (colsOf W J) I).val (crhs (colsOf W J) (W.col j) I).val).val = some x) :
    (∀ k, scalarBits (x k) ≤ sampleBits J.length N) ∧
    ∀ i, scalarBits (∑ k, W i (J.get k) * x k) ≤
      2 * ((Nat.log 2 (J.length+1) + 1 + (N+N)) * (J.length+1) + 1) := by
  rw [cgram_val, crhs_val] at hx
  exact normal_minor (Fintype.card_fin J.length) W I J.get j x hw hx

private theorem selected_height {u : ℕ} (hw : ∑ i, ∑ l, scalarBits (W i l) ≤ N)
    {I : Fin (Fintype.card (Fin J.length)) → Fin s}
    (h : walkCandidate (colsOf W J) (W.col j) u I = some x) :
    ∀ k, scalarBits (x k) ≤ sampleBits J.length N := by
  have hval := (cwalkCandidate_val (colsOf W J) (W.col j) u I).trans h
  simp only [cwalkCandidate, Counted.bind_val] at hval
  split at hval
  · cases hval
  · next y hy =>
    simp only [Counted.bind_val, Counted.pure_val] at hval
    split at hval
    · cases hval
      exact (sampled_solution_height hw hy).1
    · cases hval

/-- Covers both enumeration branches in the column scan and the second pass
computing coordinates. Repeated column or sample indices need no exception. -/
theorem column_fit_height {u : ℕ} (hw : ∑ i, ∑ l, scalarBits (W i l) ≤ N)
    (h : fitSearch (colsOf W J) (W.col j) u = some x) :
    ∀ k, scalarBits (x k) ≤ sampleBits J.length N := by
  unfold fitSearch at h
  split at h
  · next ht => intro k; have := k.isLt; omega
  · split at h
    · rw [walkPhase_eq] at h
      obtain ⟨_, -, hn⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨_, -, hr⟩ := List.exists_of_findSome?_eq_some hn
      exact selected_height hw hr
    · obtain ⟨_, -, hi⟩ := List.exists_of_findSome?_eq_some h
      exact selected_height hw hi

theorem coords_height {γ : ℕ} (hw : ∑ i, ∑ l, scalarBits (W i l) ≤ N)
    {B : Matrix (Fin J.length) (Fin v) ℚ} (h : coords W γ J = some B) :
    ∀ k j, scalarBits (B k j) ≤ sampleBits J.length N := by
  unfold coords at h
  split at h
  · next hall =>
    cases h
    exact fun k l => column_fit_height hw (Option.some_get (hall l)).symm k
  · cases h

theorem transpose_coords_height {d : ℕ} {L : List (Fin s)}
    (hw : ∑ i, ∑ l, scalarBits (W i l) ≤ N)
    {B : Matrix (Fin L.length) (Fin s) ℚ} (h : coords Wᵀ d L = some B) :
    ∀ k j, scalarBits (B k j) ≤ sampleBits L.length N := by
  apply coords_height _ h
  simp only [transpose_apply]
  rw [Finset.sum_comm]
  exact hw

#check sampled_solution_height
#print axioms sampled_solution_height
#print axioms column_fit_height
#print axioms coords_height
#print axioms transpose_coords_height
end ThresholdCounting.Recover
