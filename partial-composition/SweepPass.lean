module
public import SweepScan

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep
open Finset
variable {m : ℕ}

/-- Two banks of word cells suffice. Arithmetic in the update is modulo
    the allocated word size, even on vectors not produced by `run`. -/
def updateBank (width : ℕ) (a : Vector ℕ (2^m)) (i : Fin (2^m)) :=
  Vector.ofFn fun j : Fin (2^m) =>
    let twice := (2 * a[j.val]) % 2^width
    (twice + a[(join i j).val]) % 2^width

/-- Charge word operations, not evaluations of vector functions. Four
    per initial cell (test, write, advance, loop); six per candidate
    (read, compare, two selects, advance, loop); eight per update (two
    reads, XNOR, shift, add, store, advance, loop). Eight more per round
    cover initializing counters, appending one index and swapping banks. -/
def passes (m width : ℕ) : (t : ℕ) → Vector ℕ (2^m) × Vector (Fin (2^m)) t × ℕ
  | 0 => (Vector.ofFn fun i => if i.val = 2^m-1 then 1 else 0, #v[], 4 * 2^m)
  | t+1 =>
    let (a,h,c) := passes m width t
    let (i,n) := scan a
    (updateBank width a i, h.push i, c + 6*n + 8*a.size + 8)

private theorem fits_update {t k : ℕ} (ht : t < k) (j : Fin (2^m)) :
    let a := (run m t).1
    2 * a[j.val] + a[(join (choose a) j).val] < 2^(2*k+1) := by
  have atNext := cell_bound m (t+1) j
  simp only [run, Vector.getElem_ofFn] at atNext
  have h : 3^(t+1) ≤ 2^(2*k) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) _).trans
      (Nat.pow_le_pow_right (by decide) ht)
  exact atNext.trans_lt (h.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))

/-- Neither the shift nor the addition wraps. The same word width works
    for all rounds and all comparisons, including ties. -/
theorem passes_spec (m : ℕ) {t k : ℕ} (ht : t ≤ k) :
    passes m (2*k+1) t = ((run m t).1, (run m t).2, 4*2^m + t*(14*2^m+8)) := by
  induction t with
  | zero => simp [passes,run]
  | succ t ih =>
    rw [passes, ih (by omega)]
    simp only [scan_spec,run]
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · apply Vector.ext
      intro j hj
      have h := fits_update (m:=m) ht ⟨j,hj⟩
      dsimp only at h
      simp only [updateBank, Vector.getElem_ofFn]
      rw [Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.le_add_right _ _) h), Nat.mod_eq_of_lt h]
    · change 4*2^m + t*(14*2^m+8) + 6*2^m + 8*2^m + 8 = _
      ring

#check passes_spec
#print axioms passes_spec
end PartialComposition.Secret.Linear.Sweep
