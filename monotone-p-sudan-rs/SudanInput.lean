module
public import SudanScale
public import SudanGrid

@[expose] public section
noncomputable section
open Finset Sudan.Binary
open scoped Classical
namespace Sudan

abbrev Input (N : ℕ) := Finset (Fin N)

def Active (C N : ℕ) := 4 ≤ N ∧ 1 ≤ width C N ∧ 2*width C N < order N

theorem Large.active {C N : ℕ} (h : Large C N) : Active C N := by
  have := h.wide
  have := h.room
  exact ⟨h.n,by omega,by omega⟩

variable {C N : ℕ}

def readGrid (hn : 4 ≤ N) (x : Input N) : Finset (Grid (F N)) :=
  univ.filter fun t => coord hn t ∈ x

def pad (hn : 4 ≤ N) (S : Finset (Grid (F N))) : Input N := S.map (coord hn)

theorem read_pad (hn : 4 ≤ N) (S : Finset (Grid (F N))) : readGrid hn (pad hn S) = S := by
  ext t
  simp [readGrid,pad]

/-- Boolean language on exactly N coordinates. A finite subset is its bit
vector; all non-grid bits are ignored. -/
def fGS (C : ℕ) {N : ℕ} (x : Input N) : Prop :=
  if h : Active C N then Accept (2*width C N) (readGrid h.1 x) else False

def boolInput (x : Fin N → Bool) := univ.filter (fun i => x i = true)

def output (C : ℕ) (x : Fin N → Bool) : Bool := decide (fGS C (boolInput x))

@[simp] theorem output_true {x : Fin N → Bool} : output C x = true ↔ fGS C (boolInput x) := by
  simp [output]

theorem grid_spec (h : Active C N) (x : Input N) :
    fGS C x ↔ cutoff (order N) (2*width C N) < (readGrid h.1 x).card ∨
      ∃ P : Polynomial (F N), P.natDegree ≤ 2*width C N ∧ graph P ⊆ readGrid h.1 x := by
  rw [fGS,dite_eq_left h,Accept,Binary.size h.1]

theorem inactive (h : ¬Active C N) (x : Input N) : ¬fGS C x := by rw [fGS,dite_eq_right h]; simp

theorem fGS_pad (h : Active C N) : (fGS C ∘ pad h.1) = Accept (2*width C N) := by
  funext s; rw [Function.comp_apply,fGS,dite_eq_left h,read_pad]

/-- Lemma 3.1. -/
theorem monotone (C N : ℕ) : Monotone (fGS C (N := N)) := by
  intro x y hxy hx
  unfold fGS at *
  split at hx
  next h =>
    rw [dite_eq_left h]
    exact monotone_grid _ (show readGrid h.1 x ⊆ readGrid h.1 y from
      fun _ ha => mem_filter.mpr ⟨mem_univ _,hxy (mem_filter.mp ha).2⟩) hx
  next => exact hx.elim

theorem monotone_output (C N : ℕ) : Monotone (output C (N := N)) := by
  intro x y h
  apply Bool.le_iff_imp.mpr
  rw [output_true,output_true]
  apply monotone C N
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,Bool.le_iff_imp.mp (h i) (mem_filter.mp hi).2⟩

end Sudan
