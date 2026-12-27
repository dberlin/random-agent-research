module

public import FilteredWords.Basic

@[expose] public section

/-! # Homogeneous monotone sum-product circuits (note §6, "Circuit application")

A circuit with `N` gates numbered `0, …, N-1` (`Fin N`): every gate is a variable leaf `x` with a
real weight `a` (nonnegative in a well-formed circuit; the note asks for rationals, reals are more
general), a sum of two earlier gates, or a product of two earlier gates. A degree is attached to
every gate and required to be consistent (`Circuit.WF`): leaves have degree one, the two inputs of
a sum have the degree of the sum, and the degree of a product is the sum of the degrees of its
inputs (homogeneity). The output gate has degree `h = C.h` (automatically `h ≥ 1`, `deg_pos`).

`poly g` is the polynomial computed at gate `g` (an `MvPolynomial Var ℝ`). The target `mass col` is
the coefficient mass of the monomials of degree `h` of the output polynomial whose `h` variable
occurrences form an independent family in each of the `c` linear matroids given by the columns
`col j : Var → (Fin (r j) → F)` over one common field `F` (`IndepMono`: no variable is repeated, and
the columns of the variables occurring are linearly independent; a repeated variable is a dependent
family).

`len g` is the block length of gate `g` in the encoding of `CircuitProgram.lean`: `1` for a leaf,
`1 + max` for a sum (one token position plus the longer child block), the sum of the children's
lengths for a product. It is the maximal number of positions of a parse, polynomial in the circuit
size and `h` (`len_le : len g ≤ 2 · deg g · (g + 1)`). -/

namespace FilteredWords

open Finset

/-- A gate of a circuit with `N` gates. -/
inductive CGate (Var : Type*) (N : ℕ) where
  /-- A variable leaf `x` with weight `a`. -/
  | leaf (x : Var) (a : ℝ)
  /-- The sum of gates `i` and `j`. -/
  | add (i j : Fin N)
  /-- The product of gates `i` and `j`. -/
  | mul (i j : Fin N)

/-- A binary sum-product circuit with gates `Fin N`, a degree for every gate and an output gate. -/
structure Circuit (Var : Type*) (N : ℕ) where
  gate : Fin N → CGate Var N
  deg : Fin N → ℕ
  out : Fin N

/-- Independence of the variable occurrences of a monomial `m` for columns `v`: no variable occurs
twice, and the columns of the occurring variables are linearly independent over `F`. -/
def IndepMono (F : Type*) {Var M : Type*} [Field F] [AddCommGroup M] [Module F M] (v : Var → M)
    (m : Var →₀ ℕ) : Prop :=
  (∀ x, m x ≤ 1) ∧ LinearIndependent F (fun x : m.support => v x)

namespace Circuit

variable {Var : Type*} {N : ℕ} (C : Circuit Var N)

/-- Well-formedness: nonnegative leaf weights, inputs are earlier gates, homogeneous degrees. -/
structure WF : Prop where
  leaf : ∀ g x a, C.gate g = .leaf x a → 0 ≤ a ∧ C.deg g = 1
  add : ∀ g i j, C.gate g = .add i j → i < g ∧ j < g ∧ C.deg i = C.deg g ∧ C.deg j = C.deg g
  mul : ∀ g i j, C.gate g = .mul i j → i < g ∧ j < g ∧ C.deg g = C.deg i + C.deg j

/-- The degree `h` of the circuit (degree of the output gate). -/
def h : ℕ := C.deg C.out

/-- The polynomial computed at a gate (inputs that are not earlier gates are read as `0`; this
never happens in a well-formed circuit). -/
noncomputable def poly (g : Fin N) : MvPolynomial Var ℝ :=
  match C.gate g with
  | .leaf x a => MvPolynomial.C a * MvPolynomial.X x
  | .add i j => if _hi : i < g then if _hj : j < g then poly i + poly j else 0 else 0
  | .mul i j => if _hi : i < g then if _hj : j < g then poly i * poly j else 0 else 0
termination_by g.val
decreasing_by all_goals simp_wf; assumption

/-- Block length of a gate (maximal number of positions of a parse in the encoding). -/
def len (g : Fin N) : ℕ :=
  match C.gate g with
  | .leaf _ _ => 1
  | .add i j => if _hi : i < g then if _hj : j < g then 1 + max (len i) (len j) else 1 else 1
  | .mul i j => if _hi : i < g then if _hj : j < g then len i + len j else 1 else 1
termination_by g.val
decreasing_by all_goals simp_wf; assumption

/-- The target: coefficient mass of the monomials of degree `h` of the output polynomial whose
occurrences are independent in each of the `c` matroids `col j`. -/
noncomputable def mass {F : Type*} [Field F] {c : ℕ} {r : Fin c → ℕ}
    (col : (j : Fin c) → Var → Fin (r j) → F) : ℝ := by
  classical exact ∑ m ∈ (C.poly C.out).support,
    if m.degree = C.h ∧ ∀ j, IndepMono F (col j) m then (C.poly C.out).coeff m else 0

/-! ### Equation lemmas -/

variable {C}

theorem poly_leaf {g : Fin N} {x : Var} {a : ℝ} (hg : C.gate g = .leaf x a) :
    C.poly g = MvPolynomial.C a * MvPolynomial.X x := by
  rw [poly]; simp only [hg]

theorem poly_add {g i j : Fin N} (hg : C.gate g = .add i j) (hi : i < g) (hj : j < g) :
    C.poly g = C.poly i + C.poly j := by
  rw [poly]; simp only [hg, hi, hj, dite_true]

theorem poly_mul {g i j : Fin N} (hg : C.gate g = .mul i j) (hi : i < g) (hj : j < g) :
    C.poly g = C.poly i * C.poly j := by
  rw [poly]; simp only [hg, hi, hj, dite_true]

theorem len_leaf {g : Fin N} {x : Var} {a : ℝ} (hg : C.gate g = .leaf x a) : C.len g = 1 := by
  rw [len]; simp only [hg]

theorem len_add {g i j : Fin N} (hg : C.gate g = .add i j) (hi : i < g) (hj : j < g) :
    C.len g = 1 + max (C.len i) (C.len j) := by
  rw [len]; simp only [hg, hi, hj, dite_true]

theorem len_mul {g i j : Fin N} (hg : C.gate g = .mul i j) (hi : i < g) (hj : j < g) :
    C.len g = C.len i + C.len j := by
  rw [len]; simp only [hg, hi, hj, dite_true]

/-- Block lengths are positive (for every circuit). -/
theorem len_pos (g : Fin N) : 0 < C.len g := by
  induction hn : g.val using Nat.strong_induction_on generalizing g with
  | _ n ih =>
    subst hn
    rw [len]
    split
    · exact Nat.one_pos
    · split_ifs <;> omega
    · rename_i i j _
      split_ifs with hi hj
      · have := ih i.val hi i rfl
        omega
      · exact Nat.one_pos
      · exact Nat.one_pos

/-- Degrees are positive in a well-formed circuit. -/
theorem deg_pos (hC : C.WF) (g : Fin N) : 1 ≤ C.deg g := by
  induction hn : g.val using Nat.strong_induction_on generalizing g with
  | _ n ih =>
    subst hn
    rcases hg : C.gate g with ⟨x, a⟩ | ⟨i, j⟩ | ⟨i, j⟩
    · exact (hC.leaf g x a hg).2.ge
    · obtain ⟨hi, -, hd, -⟩ := hC.add g i j hg
      rw [← hd]; exact ih i.val hi i rfl
    · obtain ⟨hi, -, hd⟩ := hC.mul g i j hg
      have := ih i.val hi i rfl
      omega

/-- The degree `h` is positive. -/
theorem h_pos (hC : C.WF) : 1 ≤ C.h := deg_pos hC C.out

/-- Block lengths are polynomial: `len g ≤ 2 · deg g · (g + 1)`. -/
theorem len_le (hC : C.WF) (g : Fin N) : C.len g ≤ 2 * C.deg g * (g.val + 1) := by
  induction hn : g.val using Nat.strong_induction_on generalizing g with
  | _ n ih =>
    subst hn
    rcases hg : C.gate g with ⟨x, a⟩ | ⟨i, j⟩ | ⟨i, j⟩
    · rw [len_leaf hg, (hC.leaf g x a hg).2]; omega
    · obtain ⟨hi, hj, hdi, hdj⟩ := hC.add g i j hg
      rw [len_add hg hi hj]
      have h1 := ih i.val hi i rfl
      have h2 := ih j.val hj j rfl
      rw [hdi] at h1; rw [hdj] at h2
      have hd := deg_pos hC g
      have hi' : i.val + 1 ≤ g.val := hi
      have hj' : j.val + 1 ≤ g.val := hj
      have e1 : 2 * C.deg g * (i.val + 1) ≤ 2 * C.deg g * g.val := Nat.mul_le_mul_left _ hi'
      have e2 : 2 * C.deg g * (j.val + 1) ≤ 2 * C.deg g * g.val := Nat.mul_le_mul_left _ hj'
      have e3 : 2 * C.deg g * (g.val + 1) = 2 * C.deg g * g.val + 2 * C.deg g := by ring
      rw [e3]
      have : max (C.len i) (C.len j) ≤ 2 * C.deg g * g.val := max_le (h1.trans e1) (h2.trans e2)
      omega
    · obtain ⟨hi, hj, hd⟩ := hC.mul g i j hg
      rw [len_mul hg hi hj]
      have h1 := ih i.val hi i rfl
      have h2 := ih j.val hj j rfl
      have hi' : i.val + 1 ≤ g.val + 1 := by have : i.val < g.val := hi; omega
      have hj' : j.val + 1 ≤ g.val + 1 := by have : j.val < g.val := hj; omega
      have e1 : 2 * C.deg i * (i.val + 1) ≤ 2 * C.deg i * (g.val + 1) := Nat.mul_le_mul_left _ hi'
      have e2 : 2 * C.deg j * (j.val + 1) ≤ 2 * C.deg j * (g.val + 1) := Nat.mul_le_mul_left _ hj'
      have e3 : 2 * C.deg g * (g.val + 1) =
          2 * C.deg i * (g.val + 1) + 2 * C.deg j * (g.val + 1) := by rw [hd]; ring
      omega

end Circuit

end FilteredWords
