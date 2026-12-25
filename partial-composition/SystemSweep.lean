module
public import SweepColumns

@[expose] public section
namespace PartialComposition.Secret.Linear.Systematic
open Finset Sweep
variable {m t : ℕ}

private theorem first_zero {n : ℕ} [NeZero n] (a : Vector ℕ n) (i : Fin n)
    (zero : a[i.val] = 0) (before : ∀ j : Fin n, j.val < i.val → 0 < a[j.val]) :
    choose a = i := by
  obtain ⟨j, _, hj⟩ := exists_mem_eq_inf' univ_nonempty (key a)
  have h := inf'_le (key a) (mem_univ i)
  rw [hj] at h
  rw [Sweep.choose, hj]
  change j = i
  have p : a[j.val] = a[i.val] ∧ j ≤ i :=
    (Prod.Lex.le_iff.mp h).resolve_left (show ¬ a[j.val] < a[i.val] by omega)
  exact le_antisymm p.2 (le_of_not_gt fun lt => (before j lt).ne' (p.1.trans zero))

private theorem origin (h : 0 < m) : choose (run m 0).1 = 0 := by
  apply first_zero
  · have gt : 2^0 < 2^m := Nat.pow_lt_pow_right (by decide) h
    simp [run, show 0 ≠ 2^m - 1 by omega]
  · exact fun j hj => False.elim (Nat.not_lt_zero j.val hj)

private theorem xor_zero_iff (x y : ℕ) : x ^^^ y = 0 ↔ x = y := by
  constructor
  · intro h
    simpa only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] using
      congrArg (fun a => a ^^^ y) h
  · rintro rfl
    exact Nat.xor_self x

/-- The next bit doubles the initial interval by adjoining its translate. -/
private theorem split_bit (x t : ℕ) :
    x < 2^(t+1) ↔ x < 2^t ∨ (2^t ^^^ x) < 2^t := by
  have low (y : ℕ) : y < 2^t ↔ y / 2^t = 0 := by
    rw [← Nat.lt_one_iff, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos t), one_mul]
  rw [pow_succ', ← Nat.div_lt_iff_lt_mul (Nat.two_pow_pos t), low x, low (2^t ^^^ x),
    Nat.xor_div_two_pow, Nat.div_self (Nat.two_pow_pos t), xor_zero_iff]
  generalize x / 2^t = q
  omega

private theorem next_choice (h : t + 1 < m)
    (hs : ∀ j : Fin (2^m), 0 < (run m (t+1)).1[j.val] ↔
      j.val < 2^t ∨ (j.val ^^^ (2^m - 1)) < 2^t) :
    (choose (run m (t+1)).1).val = 2^t := by
  have small : 2^t < 2^(t+1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self t)
  have room : 2^(t+1) < 2^m := Nat.pow_lt_pow_right (by decide) h
  let i : Fin (2^m) := ⟨2^t, small.trans room⟩
  change (choose (run m (t+1)).1).val = i.val
  apply congrArg Fin.val
  apply first_zero
  · apply Nat.eq_zero_of_not_pos
    intro pos
    have hc : (2^t ^^^ (2^m - 1)) < 2^t := ((hs i).mp pos).resolve_left (lt_irrefl _)
    have bad := Nat.xor_lt_two_pow small (hc.trans small)
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at bad
    omega
  · exact fun j hj => (hs j).mpr (.inl hj)

private theorem advance (m t : ℕ) (j : Fin (2^m)) :
    0 < (run m (t+1)).1[j.val] ↔ 0 < (run m t).1[j.val] ∨
      0 < (run m t).1[(join (choose (run m t).1) j).val] := by
  simp only [run, Vector.getElem_ofFn]
  exact (show ∀ a b : ℕ, 0 < 2 * a + b ↔ 0 < a ∨ 0 < b by omega)
    (run m t).1[j.val] (run m t).1[(join (choose (run m t).1) j).val]

/-- After the first update both endpoints occur. Each subsequent independent
    choice doubles the two intervals, preserving their complement symmetry. -/
theorem support (h : t < m) (j : Fin (2^m)) :
    0 < (run m (t+1)).1[j.val] ↔ j.val < 2^t ∨ (j.val ^^^ (2^m - 1)) < 2^t := by
  induction t generalizing j with
  | zero =>
    have initial (i : Fin (2^m)) :
        0 < (run m 0).1[i.val] ↔ (i.val ^^^ (2^m - 1)) < 2^0 := by
      simp [run, xor_zero_iff]
      split <;> simp [*]
    rw [advance, initial, initial, origin h]
    simp only [join, Fin.val_zero, Nat.zero_xor, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero,
      or_comm]
  | succ t ih =>
    have hs := ih (by omega)
    rw [advance, hs j, hs (join _ j), split_bit j.val t, split_bit (j.val ^^^ (2^m - 1)) t]
    simp only [join, next_choice h hs, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    tauto

theorem picked {m t : ℕ} (h : t < m) :
    (Sweep.choose (Sweep.run m t).1).val = if t = 0 then 0 else 2^(t-1) := by
  cases t with
  | zero => rw [origin h]; rfl
  | succ t => exact next_choice h (support (by omega))

theorem first_index {m k : ℕ} (j : Fin k) (hj : j.val < m) :
    (Sweep.run m k).2[j.val].val = if j.val = 0 then 0 else 2^(j.val-1) := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    by_cases h : j.val < k
    · rw [run, Vector.getElem_push_lt h]
      exact ih ⟨j.val,h⟩ hj
    · have e : j = Fin.last k := Fin.ext (by simp; omega)
      subst j
      exact (congrArg Fin.val (Vector.getElem_push_eq (xs := (run m k).2)
        (x := choose (run m k).1))).trans (picked hj)

#check support
#print axioms support
#check picked
#print axioms picked
#check first_index
#print axioms first_index
end PartialComposition.Secret.Linear.Systematic
