module
public import WordPencil
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
namespace QuantumSpaceGap
open Finset Matrix Module

/-- At the first nonzero coefficient the initial orbit segment must be
independent. No positivity or halting assumption is needed. -/
theorem first_time {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    (P : Matrix ι ι K) (a b : ι → K) (success : ∃ j : ℕ, a ⬝ᵥ ((P^j) *ᵥ b) ≠ 0) :
    ∃ j < Fintype.card ι, a ⬝ᵥ ((P^j) *ᵥ b) ≠ 0 := by
  classical
  let n := Nat.find success
  have hn : a ⬝ᵥ ((P^n) *ᵥ b) ≠ 0 := Nat.find_spec success
  let v (i : Fin (n+1)) := (P^i.val) *ᵥ b
  have indep : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro c eq i
    by_contra hi
    let s := univ.filter fun j => c j ≠ 0
    have hs : s.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    let j := s.max' hs
    have cj : c j ≠ 0 := (mem_filter.mp (s.max'_mem hs)).2
    have h := congrArg (fun z => a ⬝ᵥ (P^(n-j.val) *ᵥ z)) eq
    simp only [mulVec_sum, dotProduct_sum, mulVec_smul, dotProduct_smul,
      v, mulVec_mulVec, ← pow_add, mulVec_zero, dotProduct_zero] at h
    rw [sum_eq_single_of_mem j (mem_univ _)] at h
    · rw [Nat.sub_add_cancel (by omega)] at h
      exact hn ((smul_eq_zero.mp h).resolve_left cj)
    · intro k _ ne
      by_cases ck : c k = 0
      · rw [ck, zero_smul]
      have lt : k < j := lt_of_le_of_ne (s.le_max' k (mem_filter.mpr ⟨mem_univ _,ck⟩)) ne
      have zero : a ⬝ᵥ (P^(n-j.val+k.val) *ᵥ b) = 0 :=
        not_ne_iff.mp (Nat.find_min success (show n-j.val+k.val < n by omega))
      rw [zero, smul_zero]
  refine ⟨n, Nat.succ_le_iff.mp ?_, hn⟩
  simpa only [Fintype.card_fin, finrank_pi] using indep.fintype_card_le_finrank

/-- Finite search for the first positive-support event on one marked word. -/
theorem Tape.detected_iff_bounded {α : Type} {D : ℕ} (T : Tape α D) (w : List α) :
    T.detected w ↔ ∃ j < (w.length + 2) * D,
      T.initial w ⬝ᵥ ((T.transition w ^ j) *ᵥ T.exit w) ≠ 0 := by
  constructor
  · intro h
    simpa only [Tape.Index, Fintype.card_prod, Fintype.card_fin] using
      first_time (T.transition w) (T.initial w) (T.exit w) h
  · rintro ⟨j,_,h⟩
    exact ⟨j,h⟩

end QuantumSpaceGap
