module

public import DenseHCGraph
public import Mathlib.Data.Fintype.Card

@[expose] public section

namespace DenseHC

/-- A wraparound successor, without requiring a modular-arithmetic instance. -/
def ringNext {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : Fin n :=
  if h : i.val + 1 < n then ⟨i.val + 1,h⟩ else ⟨0,by omega⟩

theorem ring_cycle {n : ℕ} (hn : 2 ≤ n) : OneCycle (ringNext hn) := by
  intro P step i hi j
  let z : Fin n := ⟨0,by omega⟩
  have up : ∀ a b : Fin n, P a → a.val ≤ b.val → P b := by
    intro a b ha hab
    generalize hk : b.val - a.val = k
    induction k generalizing b with
    | zero =>
      have e : a = b := Fin.ext (by omega)
      exact e ▸ ha
    | succ k ih =>
      let u : Fin n := ⟨b.val - 1,by omega⟩
      have hu : u.val = b.val - 1 := rfl
      have hp := ih u (by omega) (by omega)
      have he : ringNext hn u = b := by
        have h : u.val + 1 < n := by omega
        simp only [ringNext,dite_eq_left h]
        exact Fin.ext (show u.val + 1 = b.val by omega)
      rw [← he]
      exact step _ hp
  let last : Fin n := ⟨n-1,by omega⟩
  have hl : last.val = n - 1 := rfl
  have e : ringNext hn last = z := by
    have h : ¬last.val + 1 < n := by omega
    simp [ringNext,h,z]
  have hz := step last (up i last hi (by omega))
  rw [e] at hz
  exact up z j hz (Nat.zero_le _)

theorem spine {S : Type} [Fintype S] (hs : 2 ≤ Fintype.card S) :
    ∃ next : S → S, OneCycle next ∧ ∀ i, next i ≠ i := by
  let e := Fintype.equivFin S
  refine ⟨fun i => e.symm (ringNext hs (e i)),?_,?_⟩
  · intro P step i hi j
    have h : ∀ k, P (e.symm k) → P (e.symm (ringNext hs k)) := by
      intro k hk
      simpa using step _ hk
    simpa using ring_cycle hs (fun k => P (e.symm k)) h (e i) (by simpa using hi) (e j)
  · intro i hi
    have he : ringNext hs (e i) = e i := by simpa using congrArg e hi
    unfold ringNext at he
    split at he <;> have hv := congrArg Fin.val he <;> simp only at hv <;> omega

end DenseHC
