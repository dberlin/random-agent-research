import Mathlib
import Solvable

/-!
# Programs over a monoid (unary reads and constants)

A *program* over a monoid `M` on inputs `x : Fin n → Γ` is a list of instructions; each
instruction is either a constant of `M` or reads exactly one input letter `x j` and maps it
into `M` by a fixed table.  Its value is the ordered product of the instruction values.
This is the model of Barrington–Straubing–Thérien (nonuniform programs over a monoid), and of
P2-Proof §2 ("factors are arbitrary fixed unary maps in arbitrary schedules, with repetitions
and constants").
-/

namespace GenusReadBounds

/-- One instruction of a program over `M` on `n` input letters from the alphabet `Γ`. -/
inductive Instr (Γ : Type) (n : ℕ) (M : Type) : Type
  /-- a fixed element of the monoid (no read) -/
  | const (m : M)
  /-- read letter `j` and apply the fixed table `f` -/
  | read (j : Fin n) (f : Γ → M)

namespace Instr

variable {Γ : Type} {n : ℕ} {M : Type}

/-- The value of an instruction on the input `x`. -/
def val (x : Fin n → Γ) : Instr Γ n M → M
  | const m => m
  | read j f => f (x j)

/-- The letter read by an instruction, if any. -/
def letter : Instr Γ n M → Option (Fin n)
  | const _ => none
  | read j _ => some j

end Instr

/-- A program: a list of instructions, executed (multiplied) from left to right. -/
abbrev Program (Γ : Type) (n : ℕ) (M : Type) : Type := List (Instr Γ n M)

namespace Program

variable {Γ : Type} {n : ℕ} {M : Type}

/-- The value of a program on input `x`: the ordered product of its instruction values. -/
def eval [Monoid M] (π : Program Γ n M) (x : Fin n → Γ) : M :=
  (π.map (Instr.val x)).prod

/-- The number of instructions of `π` that read letter `j`. -/
def reads (π : Program Γ n M) (j : Fin n) : ℕ :=
  π.countP (fun I => decide (I.letter = some j))

end Program

end GenusReadBounds
