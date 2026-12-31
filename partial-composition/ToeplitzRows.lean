module

public import TermTransfer
public import Mathlib.Data.ZMod.Basic

@[expose] public section
namespace PartialComposition.Isolation.Toeplitz
open Finset

abbrev Word (m : ℕ) := Fin m → ZMod 2
abbrev Random (m : ℕ) := Word (2*m) × Word m
variable {m : ℕ}

/-- Diagonal indexing after reversing the columns. The final bit is
    deliberately unused, so that the key has exactly two m-bit words. -/
def addr (i j : Fin m) : Fin (2*m) := ⟨i.val+j.val,by omega⟩

def row (x : Word m) (u : Word (2*m)) (i : Fin m) := ∑ j, x j * u (addr i j)

def hash (x : Word m) (r : Random m) (i : Fin m) := row x r.1 i + r.2 i

lemma row_add (x : Word m) (u v : Word (2*m)) (i : Fin m) :
    row x (u+v) i = row x u i + row x v i := by
  simp only [row,Pi.add_apply,mul_add,sum_add_distrib]

lemma row_sub (x y : Word m) (u : Word (2*m)) : row (x-y) u = row x u - row y u := by
  funext i
  simp only [row,Pi.sub_apply,sub_mul,sum_sub_distrib]

private lemma step (x : Word m) {j : Fin m} (top : ∀ k, j < k → x k = 0)
    (i : Fin m) (a : ZMod 2) : let v := fun z => if z = addr i j then a else 0
    row x v i = x j * a ∧ ∀ l < i, row x v l = 0 := by
  intro v
  constructor
  · unfold row
    rw [sum_eq_single_of_mem j (mem_univ _)]
    · simp [v]
    intro k _ hk
    have ne : addr i k ≠ addr i j := fun h => hk (Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)))
    simp [v,ne]
  intro l hl
  apply sum_eq_zero
  intro k _
  by_cases h : addr l k = addr i j
  · have e : l.val+k.val = i.val+j.val := congrArg Fin.val h
    rw [top k (by omega),zero_mul]
  simp [v,h]

/-- A triangular pivot proof: every nonzero difference produces every
    prescribed m-bit word. There is no advice or good-key hypothesis. -/
theorem realizes {x : Word m} (ne : x ≠ 0) (y : Word m) : ∃ u, row x u = y := by
  let S := univ.filter fun j => x j ≠ 0
  have hn : S.Nonempty := by
    obtain ⟨i,h⟩ := Function.ne_iff.mp ne
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  let j := S.max' hn
  have nz := (mem_filter.mp (S.max'_mem hn)).2
  have top (k) (h : j < k) : x k = 0 := by
    by_contra bad
    exact h.not_ge (Finset.le_max' S k (mem_filter.mpr ⟨mem_univ _,bad⟩))
  have unit : x j = 1 := (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) (x j) nz
  have solve (t : ℕ) (h : t ≤ m) : ∃ u, ∀ i : Fin m, i.val < t → row x u i = y i := by
    induction t with
    | zero => exact ⟨0,fun i hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ t ih =>
      obtain ⟨u,ok⟩ := ih (by omega)
      let i : Fin m := ⟨t,h⟩
      let a := y i-row x u i
      let v : Word (2*m) := fun z => if z = addr i j then a else 0
      obtain ⟨here,earlier⟩ := step x top i a
      refine ⟨u+v,fun l hl => ?_⟩
      rw [row_add]
      unfold v
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hl) with lt|eq
      · rw [earlier l (show l < i from lt),add_zero,ok l lt]
      rw [show l = i from Fin.ext eq,here]
      unfold a
      rw [unit,one_mul]
      abel
  obtain ⟨u,ok⟩ := solve m le_rfl
  exact ⟨u,funext fun i => ok i i.isLt⟩

end PartialComposition.Isolation.Toeplitz
