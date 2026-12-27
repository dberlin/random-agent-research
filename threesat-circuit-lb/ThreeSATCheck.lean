module

public import ThreeSAT
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! The checker's two-clause example. Instead of rerunning a solver 4096 times,
we prove a single identity covering every one of the 4096 bit strings. -/

namespace ThreeSAT

section ANF
variable {V : Type} [DecidableEq V]

/-- Extend an assignment to the support by zero on every other coordinate. -/
def zeroOutside (S : Finset V) (t : S → Bool) (i : V) :=
  if hi : i ∈ S then t ⟨i,hi⟩ else false

/-- Boolean Möbius inversion in characteristic two: sum the values at all
subsets of the support; the alternating signs all reduce to one. -/
noncomputable def anfCoeff (F : Fn V) (S : Finset V) : ZMod 2 :=
  ∑ t : S → Bool, bit (F (zeroOutside S t))

/-- Algebraic degree on the active variables, with the zero polynomial assigned
degree zero. -/
noncomputable def anfDegree (A : Finset V) (F : Fn V) : ℕ :=
  (A.powerset.filter fun S => anfCoeff F S ≠ 0).sup Finset.card

/-- Lemma 1, Schnorr's inequality for arbitrary degree, not only full degree. -/
theorem Circuit.degree_bound {A : Finset V} {F : Fn V} (C : Circuit A F) :
    anfDegree A F ≤ C.nonlinear + 1 := by
  apply Finset.sup_le
  intro S hS
  have full : FullDegree (F ∘ zeroOutside S) := (Finset.mem_filter.mp hS).2
  have pr : Projection A (zeroOutside S) := by
    intro i _
    by_cases hi : i ∈ S
    · exact .inr ⟨⟨i,hi⟩, id, fun t => by simp [zeroOutside, hi]⟩
    · exact .inl ⟨false, fun t => by simp [zeroOutside, hi]⟩
  simpa only [Fintype.card_coe] using C.schnorr pr full

end ANF

/-- Equivalent finite-domain specification: the witness uses exactly `2^w - 1`
variables. A literal with identifier `i+1` is true precisely when variable `i`
has the complement of its sign bit. -/
theorem finite_encoding {w : ℕ} (x : Input w → Bool) :
    SAT3 w x = true ↔
      (∀ j r, ∃ i, x (j,r,some i) = true) ∧
      ∃ a : Fin (clauses w) → Bool, ∀ j, ∃ r, ∃ i : Fin (clauses w),
        i.val + 1 = number x j r ∧ a i = !(x (j,r,none)) := by
  rw [sat_true, Satisfiable]
  have valid : ∀ j r, number x j r ≠ 0 ↔ ∃ i, x (j,r,some i) = true := by
    intro j r; simp [number, invalid]
  constructor
  · rintro ⟨ok, a, all⟩
    refine ⟨fun j r => (valid j r).mp (ok j r), fun i => a (i.val+1), ?_⟩
    intro j
    obtain ⟨r, h⟩ := all j
    have pos := ok j r
    have small : number x j r < 2^w := decode_lt _
    let i : Fin (clauses w) := ⟨number x j r - 1, by unfold clauses; omega⟩
    have eq : i.val+1 = number x j r := by dsimp [i]; omega
    refine ⟨r, i, eq, ?_⟩
    exact (congrArg a eq).trans ((show ∀ u v : Bool, u ≠ v → u = !v by decide) _ _ h)
  · rintro ⟨ok, a, all⟩
    let ext (n : ℕ) := if h : n-1 < clauses w then a ⟨n-1,h⟩ else false
    refine ⟨fun j r => (valid j r).mpr (ok j r), ext, ?_⟩
    intro j
    obtain ⟨r, i, eq, hi⟩ := all j
    refine ⟨r, ?_⟩
    rw [← eq]
    have lift : ext (i.val+1) = a i := by simp [ext]
    rw [lift, hi]; simp

end ThreeSAT

namespace ThreeSAT.Example
noncomputable section

def gadget (x : Word 2) := decide (decode x ≠ 3)

theorem odd : FullDegree gadget := by
  unfold FullDegree
  let split : Word 2 ≃ Bool × Bool :=
    ⟨fun x => (x 0,x 1), fun z i => if i = 0 then z.1 else z.2,
      by intro x; funext i; fin_cases i <;> rfl, by intro z; rfl⟩
  rw [← Equiv.sum_comp split.symm (fun t => bit (gadget t)), Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, split]
  decide +revert

/-- First three rows force 4,5,6 false. The next ten require 7. Rows 13,14
are the two free clauses; `true` at bit 2 and `false` at bit 3 encode prefix 01. -/
def low (t : Bits 2 2 → Bool) (j : Fin (clauses 4)) (r : Fin 3) : Word 2 :=
  if j.val < 3 then fun i => if i = 0 then decide (j.val = 1) else decide (j.val = 2)
  else if j.val < 13 then fun _ => true
  else Blocks.row t (⟨j.val - 13, by have := j.isLt; norm_num [clauses] at this; omega⟩,r)

def input (t : Bits 2 2 → Bool) : Input 4 → Bool
  | (j,_,none) => decide (j.val < 3)
  | (j,r,some i) => (Fin.snoc (high (low t j r)) false : Word 4) i

theorem num (t : Bits 2 2 → Bool) (j : Fin (clauses 4)) (r : Fin 3) :
    number (input t) j r = 4 + decode (low t j r) := by
  rw [number, decode_last]
  simp only [input, Fin.snoc_castSucc, Fin.snoc_last, high_key]
  norm_num [key]

theorem forced (t : Bits 2 2 → Bool) (j : Fin (clauses 4)) (hj : j.val < 3) (r : Fin 3) :
    number (input t) j r = 4 + j.val := by
  rw [num, low, ite_eq_left hj]
  have h : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
  rcases h with h|h|h <;> simp [decode, Fin.sum_univ_two, h]

theorem free (t : Bits 2 2 → Bool) (j : Fin 2) (r : Fin 3) :
    number (input t) ⟨13 + j.val, by norm_num [clauses]; omega⟩ r =
      4 + decode (Blocks.row t (j,r)) := by
  rw [num, low]
  simp only [ite_eq_right (show ¬13+j.val < 3 by omega),
    ite_eq_right (show ¬13+j.val < 13 by omega), Nat.add_sub_cancel_left]

theorem agrees : SAT3 4 ∘ input = Blocks.formula 2 gadget := by
  funext t
  apply Bool.eq_iff_iff.mpr
  rw [Function.comp_apply, sat_true, Blocks.formula_true 2 gadget (by decide)]
  constructor
  · rintro ⟨_, a, ha⟩
    have neg : ∀ i : ℕ, i < 3 → a (4+i) = false := by
      intro i hi
      obtain ⟨r, hr⟩ := ha ⟨i, by norm_num [clauses]; omega⟩
      rw [forced _ _ hi] at hr
      simpa [input, hi] using hr
    intro j
    obtain ⟨r, hr⟩ := ha ⟨13 + j.val, by norm_num [clauses]; omega⟩
    rw [free] at hr
    have pos : a (4 + decode (Blocks.row t (j,r))) ≠ false := by
      simpa only [input, decide_eq_false (show ¬13+j.val < 3 by omega)] using hr
    have d := decode_lt (Blocks.row t (j,r))
    have eq : decode (Blocks.row t (j,r)) = 3 := by
      by_contra ne; exact pos (neg _ (by norm_num at d; omega))
    exact ⟨r, by simp [gadget, eq]⟩
  · intro yes
    refine ⟨fun j r => by rw [num]; omega, fun n => decide (n = 7), ?_⟩
    intro j
    by_cases hj : j.val < 3
    · refine ⟨0, ?_⟩
      rw [forced _ _ hj]; simp [input, hj]; omega
    by_cases hd : j.val < 13
    · refine ⟨0, ?_⟩
      rw [num]; simp [input, low, hj, hd, decode, Fin.sum_univ_two]
    have bound := j.isLt; norm_num [clauses] at bound
    let i : Fin 2 := ⟨j.val-13, by omega⟩
    obtain ⟨r, hr⟩ := yes i
    have eq : decode (Blocks.row t (i,r)) = 3 := by simpa [gadget] using hr
    refine ⟨r, ?_⟩
    have key : low t j r = Blocks.row t (i,r) := by simp [low, hj, hd, i]
    rw [num, key, eq]; simp [input, hj]

theorem all_inputs : Fintype.card (Bits 2 2 → Bool) = 4096 ∧
    (∀ t j r, number (input t) j r ≠ 0) ∧ SAT3 4 ∘ input = Blocks.formula 2 gadget ∧
      FullDegree (SAT3 4 ∘ input) := by
  refine ⟨by norm_num [Bits, Block], fun t j r => by rw [num]; omega, agrees, ?_⟩
  rw [agrees]; exact Blocks.full 2 (by decide) odd

end
end ThreeSAT.Example
