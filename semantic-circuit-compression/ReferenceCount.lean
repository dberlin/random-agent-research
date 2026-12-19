import Std

/-!
Finite reference counts for Section 4 of SemanticCircuitCompression.md.
At leaf j (numbered from zero) the enlarged alphabet has n primary symbols
and gate IDs 1,...,j.  A word is a choice for each of the first r leaves.
The equalities below clear probability denominators, using only naturals.
-/
namespace SemanticCompression.References

/-- Number of words with per-position alphabet sizes `width`. -/
def words (width : Nat → Nat) : Nat → Nat
  | 0 => 1
  | r + 1 => words width r * width r

def total (n r : Nat) : Nat := words (fun j => n + j) r

/-- Delete the single symbol for gate i from each alphabet containing it. -/
def missing (n i r : Nat) : Nat :=
  words (fun j => if i ≤ j then n + j - 1 else n + j) r

private theorem before (n i r : Nat) (h : r ≤ i) : missing n i r = total n r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have lt : ¬ i ≤ r := by omega
    change missing n i r * (if i ≤ r then n+r-1 else n+r) = total n r * (n+r)
    rw [ite_eq_right lt, ih (by omega)]

/-- The probability of missing i is (n+i−1)/(n+s), for 1 ≤ i ≤ s. -/
theorem missing_fraction (n i s : Nat) (h : i ≤ s) :
    missing n i (s+1) * (n+s) = total n (s+1) * (n+i-1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero =>
    change missing n i i * (if i ≤ i then n+i-1 else n+i) * (n+i) =
      total n i * (n+i) * (n+i-1)
    rw [ite_eq_left (Nat.le_refl i), before n i i (Nat.le_refl i)]
    ac_rfl
  | succ k ih =>
    let s := i+k
    have step : i ≤ s+1 := by unfold s; omega
    change missing n i (s+1) * (if i ≤ s+1 then n+(s+1)-1 else n+(s+1)) * (n+(s+1)) =
      total n (s+1) * (n+(s+1)) * (n+i-1)
    rw [ite_eq_left step, show n+(s+1)-1 = n+s by omega, ih (Nat.le_add_right i k)]
    ac_rfl

/-- Sum over i=1,...,m. Equivalently, count (word, missing gate) pairs. -/
def incidences (n r : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => incidences n r m + missing n (m+1) r

private theorem partial_sum (n s m : Nat) (h : m ≤ s) :
    2 * (n+s) * incidences n (s+1) m + total n (s+1) * m =
      total n (s+1) * m * (2*n+m) := by
  induction m with
  | zero => simp [incidences]
  | succ m ih =>
    have prev := ih (by omega)
    have next := missing_fraction n (m+1) s h
    rw [show n + (m+1) - 1 = n+m by omega] at next
    rw [incidences]
    grind

/-- For s≥1, twice the mean number of missing nonroot IDs times n+s
is exactly (s−1)(2n+s−2). No independence of missing-ID events is assumed. -/
theorem expectation (n s : Nat) (hn : 0 < n) (hs : 0 < s) :
    2 * (n+s) * incidences n (s+1) (s-1) =
      total n (s+1) * (s-1) * (2*n+s-2) := by
  have p := partial_sum n s (s-1) (by omega)
  rw [show 2*n+(s-1) = (2*n+s-2)+1 by omega, Nat.mul_succ] at p
  exact Nat.add_right_cancel p

/-- Lower bound E[U] ≥ s/2 − 1, in integral form. -/
theorem expectation_lower (n s : Nat) (hn : 0 < n) (hs : 0 < s) :
    s * total n (s+1) ≤ 2 * incidences n (s+1) (s-1) + 2 * total n (s+1) := by
  have p := expectation n s hn hs
  obtain ⟨x, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  obtain ⟨y, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hs)
  rw [show 2*x.succ+y.succ-2 = 2*x+y+1 by omega, Nat.succ_sub_one] at p
  rw [Nat.succ_sub_one]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < x.succ+y.succ by omega)
  have slack : 0 ≤ (x*y + x+2) * total x.succ (y.succ+1) := Nat.zero_le _
  grind

#print axioms missing_fraction
#print axioms expectation
#print axioms expectation_lower
end SemanticCompression.References
