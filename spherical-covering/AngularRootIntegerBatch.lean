module

public import AngularRootIntegerScan

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.IntegerScan

/-- Check a contiguous block of time rows with the same column tests as `scan`. -/
def batch (start count dx : ℕ) (den : ℤ) (D E : List (List ℤ)) (W N : List ℤ) : Bool :=
  rows den (dx+1) (List.zipWith (column den) W N) count (D.drop start) (E.drop start)

variable {s n m dt dx : ℕ} {den : ℤ} {D E : List (List ℤ)} {W N : List ℤ}

private lemma rows_join {width : ℕ} {cols : List (ℤ × ℤ)}
    (h : rows den width cols n D E = true)
    (k : rows den width cols m (D.drop n) (E.drop n) = true) :
    rows den width cols (n+m) D E = true := by
  induction n generalizing D E with
  | zero => simpa using k
  | succ n ih =>
    cases D with
    | nil => simp [rows] at h
    | cons d ds =>
      cases E with
      | nil => simp [rows] at h
      | cons e es =>
        rw [rows,Bool.and_eq_true] at h
        rw [Nat.succ_add,rows,Bool.and_eq_true]
        exact ⟨h.1,ih h.2 k⟩

theorem batch_join (h : batch s n dx den D E W N = true)
    (k : batch (s+n) m dx den D E W N = true) : batch s (n+m) dx den D E W N = true := by
  unfold batch at h k ⊢
  apply rows_join h
  rw [List.drop_drop,List.drop_drop]
  exact k

theorem scan_of_batch (h : batch 0 (dt+1) dx den D E W N = true) :
    scan dt dx den D E W N = true := by
  simpa only [batch,List.drop_zero,scan] using h

end SphericalCovering.AngularLoss.AngularRoot.Cell.IntegerScan
