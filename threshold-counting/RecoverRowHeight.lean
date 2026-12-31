module

public import RecoverSampleHeight

@[expose] public section
namespace ThresholdCounting.Recover
open Counted Finset Matrix ImplicitRecovery

variable {s v t N γ d : ℕ}

/-- The second solve uses the original row and the coordinates returned by the
first pass. Neither input height includes the enumeration factor. -/
def rowInput (t N : ℕ) := max N (sampleBits t N)

def rowSolution (t e : ℕ) := (gramBits t e + t + t + 2)^16

private theorem sampled_row {M : Matrix (Fin v) (Fin t) ℚ} {f : Fin v → ℚ}
    {I : Fin (Fintype.card (Fin t)) → Fin v} {x : Fin t → ℚ} {e : ℕ}
    (hM : ∀ j k, Fits (M j k) e) (hf : ∀ j, Fits (f j) e)
    (hx : (csolveOption (cgram M I).val (crhs M f I).val).val = some x) :
    ∀ k, Fits (x k) (rowSolution t e) := by
  have ha : ∀ k l, Fits ((cgram M I).val k l) (gramBits t e) := by
    intro k l
    rw [cgram_val]
    exact gram_fits hM k l
  have hb : ∀ k, Fits ((crhs M f I).val k) (gramBits t e) := by
    intro k
    rw [crhs_val]
    exact rhs_fits hM hf k
  have hp := candidate_poly (n := t) (B := gramBits t e) (T := gramBits t e + t + t + 2)
    (by omega) (by omega) (by omega)
  exact fun k => (csolveOption_fits ha hb hx k).mono hp.2

private theorem row_search {M : Matrix (Fin v) (Fin t) ℚ} {f : Fin v → ℚ}
    {x : Fin t → ℚ} {e : ℕ} (hM : ∀ j k, Fits (M j k) e) (hf : ∀ j, Fits (f j) e)
    (h : fitSearch M f d = some x) : ∀ k, Fits (x k) (rowSolution t e) := by
  have step (I) (hi : walkCandidate M f d I = some x) : ∀ k, Fits (x k) (rowSolution t e) := by
    have val := (cwalkCandidate_val M f d I).trans hi
    simp only [cwalkCandidate, bind_val] at val
    split at val
    · cases val
    · next y hy =>
      simp only [bind_val, pure_val] at val
      split at val
      · cases val
        exact sampled_row hM hf hy
      · cases val
  unfold fitSearch at h
  split at h
  · next ht => subst t; intro k; exact k.elim0
  · split at h
    · rw [walkPhase_eq] at h
      obtain ⟨_, -, hn⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨_, -, hi⟩ := List.exists_of_findSome?_eq_some hn
      exact step _ hi
    · obtain ⟨_, -, hi⟩ := List.exists_of_findSome?_eq_some h
      exact step _ hi

variable {W : Matrix (Fin s) (Fin v) ℚ} {J : List (Fin v)}
    {B : Matrix (Fin J.length) (Fin v) ℚ}

private theorem row_data (hw : ∑ i, ∑ j, scalarBits (W i j) ≤ N)
    (hB : (ccoords W γ J).val = some B) :
    (∀ i j, Fits (W i j) (rowInput J.length N)) ∧
    (∀ k j, Fits (B k j) (rowInput J.length N)) := by
  rw [ccoords_val] at hB
  refine ⟨?_,fun k j => Fits.ofBits ((coords_height hw hB k j).trans (le_max_right ..))⟩
  intro i j
  have hj : scalarBits (W i j) ≤ ∑ j, scalarBits (W i j) :=
    single_le_sum (f := fun j => scalarBits (W i j)) (fun _ _ => Nat.zero_le _) (mem_univ j)
  have hi : ∑ j, scalarBits (W i j) ≤ ∑ i, ∑ j, scalarBits (W i j) :=
    single_le_sum (f := fun i => ∑ j, scalarBits (W i j)) (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact Fits.ofBits ((hj.trans (hi.trans hw)).trans (le_max_left ..))

/-- Sizes and scan cost of an arbitrary second-stage solve, before accepting
its residual. The sample need not be injective, and the rank is not promised. -/
theorem row_before_pass (hw : ∑ i, ∑ j, scalarBits (W i j) ≤ N)
    (hB : (ccoords W γ J).val = some B) (i : Fin s) (u : ℕ)
    (I : Fin (Fintype.card (Fin J.length)) → Fin v) {x : Fin J.length → ℚ}
    (hx : (csolveOption (cgram Bᵀ I).val (crhs Bᵀ (W i) I).val).val = some x) :
    let e := rowInput J.length N
    let D := rowSolution J.length e
    let G := resBits J.length e D + D + v + scalarBits u
    (∀ k, Fits (x k) D) ∧
    (∀ j, Fits ((cresidual Bᵀ (W i) x).val j) (resBits J.length e D)) ∧
    (cpass Bᵀ (W i) u x).cost ≤ passB v J.length e D G := by
  intro e D G
  obtain ⟨w,b⟩ := row_data hw hB
  have bt : ∀ j k, Fits (Bᵀ j k) e := fun j k => b k j
  have sol := sampled_row bt (w i) hx
  exact ⟨sol,cresidual_fits bt (w i) sol,cpass_cost _ _ _ _ bt (w i) sol le_rfl⟩

/-- Bound the final two-sided test even when it rejects. No existence,
correctness, orientation or distance promise on the decomposition is used. -/
theorem before_check (hw : ∑ i, ∑ j, scalarBits (W i j) ≤ N)
    (hB : (ccoords W γ J).val = some B) {X : Matrix (Fin s) (Fin J.length) ℚ}
    (hX : (crowFits W d B).val = some X) :
    let e := rowInput J.length N
    let D := rowSolution J.length e
    let G := resBits J.length e D + D + s + v + scalarBits (d : ℚ) + scalarBits (γ : ℚ)
    (∀ i k, Fits (X i k) D) ∧
    (∀ i j, Fits ((cresidual Bᵀ (W i) (X i)).val j) (resBits J.length e D)) ∧
    (ccheck W d γ B X).cost ≤ checkB s v J.length e D G := by
  intro e D G
  obtain ⟨w,b⟩ := row_data hw hB
  have bt : ∀ j k, Fits (Bᵀ j k) e := fun j k => b k j
  have sol : ∀ i k, Fits (X i k) D := by
    rw [crowFits_val] at hX
    unfold rowFits at hX
    split at hX
    · next hall =>
      cases hX
      exact fun i => row_search bt (w i) (Option.some_get (hall i)).symm
    · cases hX
  exact ⟨sol,fun i => cresidual_fits bt (w i) (sol i),ccheck_cost W d γ B X w b sol le_rfl⟩

#print axioms row_before_pass
#print axioms before_check
end ThresholdCounting.Recover
