module
public import SweepMoment
public import SweepTie
public import SweepIndex

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep
open Greedy
variable {m : ℕ}

/-- A single argmin scan followed by a single translated pass. The second
    bank holds the selected indices in chronological order. -/
def run (m : ℕ) : (t : ℕ) → Vector ℕ (2^m) × Vector (Fin (2^m)) t
  | 0 => (Vector.ofFn fun i => if i.val = 2^m-1 then 1 else 0, #v[])
  | t+1 =>
    let (a, history) := run m t
    let i := choose a
    let b := Vector.ofFn fun j : Fin (2^m) => 2 * a[j.val] + a[(join i j).val]
    (b, history.push i)

/-- The empty mask contributes the same `3^t` at all indices. -/
def Represents (t : ℕ) (a : Vector ℕ (2^m)) : Prop :=
  ∀ j : Fin (2^m), (2:ℤ)^m * a[j.val] = 3^t + moment (state (Equiv.refl (Fin m)) t) (word m j)

theorem winner {t : ℕ} {a : Vector ℕ (2^m)} (rep : Represents t a) :
    word m (choose a) = pick (Equiv.refl _) (state (Equiv.refl (Fin m)) t) := by
  apply choose_eq
  intro i j
  simp only [← Int.ofNat_le]
  rw [← mul_le_mul_iff_right₀ (by positivity : (0:ℤ) < 2^m), rep i, rep j, score, score]
  simp only [add_le_add_iff_left]

theorem represents (m t : ℕ) : Represents t (run m t).1 := by
  induction t with
  | zero =>
    intro j
    simp only [run, Vector.getElem_ofFn, state, pow_zero, initial, word_last]
    split <;> simp
  | succ t ih =>
    intro j
    let a := (run m t).1
    let i := choose a
    simp only [run, Vector.getElem_ofFn]
    change (2:ℤ)^m * (↑(2 * a[j.val] + a[(join i j).val] : ℕ)) = _
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, mul_left_comm _ (2:ℤ),
      show (2:ℤ)^m * a[j.val] = _ from ih j, show (2:ℤ)^m * a[(join i j).val] = _ from ih (join i j),
      state, translate, word_join, show word m i = _ from winner ih, pow_succ]
    ring

theorem cell_bound (m t : ℕ) (j : Fin (2^m)) : (run m t).1[j.val] ≤ 3^t := by
  induction t generalizing j with
  | zero => simp only [run, Vector.getElem_ofFn, pow_zero]; split <;> decide
  | succ t ih =>
    let i := choose (run m t).1
    simp only [run, Vector.getElem_ofFn]
    change 2 * (run m t).1[j.val] + (run m t).1[(join i j).val] ≤ _
    rw [pow_succ]
    have := ih j
    have := ih (join i j)
    omega

/-- Each stored index gives the same column, not just another minimizer. -/
theorem history_eq (m k : ℕ) (j : Fin k) :
    word m (run m k).2[j.val] = greedyColumns (Equiv.refl (Fin m)) k j := by
  have atTime (n : ℕ) (i : Fin n) : word m (run m n).2[i.val] =
      pick (Equiv.refl _) (state (Equiv.refl (Fin m)) i.val) := by
    induction n with
    | zero => exact Fin.elim0 i
    | succ n ih =>
      by_cases h : i.val < n
      · rw [run, Vector.getElem_push_lt h]
        exact ih ⟨i.val,h⟩
      · have e : i = Fin.last n := Fin.ext (by simp; omega)
        subst i
        exact (congrArg (word m) (Vector.getElem_push_eq (xs := (run m n).2)
          (x := choose (run m n).1))).trans (winner (represents m n))
  rw [atTime]
  simpa only [Nat.zero_add, state, greedyColumns] using
    (run_state (Equiv.refl (Fin m)) 0 j).symm

#check winner
#print axioms winner
#check represents
#print axioms represents
#check cell_bound
#print axioms cell_bound
#check history_eq
#print axioms history_eq
end PartialComposition.Secret.Linear.Sweep
