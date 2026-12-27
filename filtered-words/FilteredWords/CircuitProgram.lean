module

public import FilteredWords.CircuitDefs
public import FilteredWords.MainTheorem
public import FilteredWords.Wedge
public import FilteredWords.FirstExtrasFlow

@[expose] public section

/-! # The program of the circuit application (note §6, "Circuit application")

Encoding. Positions are `Fin L` with `L = len out`. Every circuit gate `g` occupies a block of
`len g` consecutive positions; a gate at a given start `p` is one program gate `main g p` (shared by
all parses using it; there are `N · L` gate-start pairs). A parse of

* a leaf `g` (variable `x`, weight `a`) is the one-letter word `lf g` at `p`, of weight `a`; its
  vector is `⊗_j ι(col'_j x)`, the compressed columns of `x` in the `c` exterior algebras;
* a sum `g = i + j`: alternative `k` (`k = false` for `i`, `true` for `j`; distinct even when
  `i = j`) is a binary piece whose first child is the token gate `tok g k p`, owning one fixed word:
  the token `tk k` at `p` followed by padding `pad` after the child block (weight one, vector `1`),
  and whose second child is the chosen input at start `p + 1`;
* a product `g = i · j`: one binary piece, children `main i p` and `main j (p + len i)`.

Binary pieces multiply vectors in the algebra `V = ⨂_{j < c} ⋀(F(z)^h)` (tensor of the `c` exterior
multiplications); the root test is the identity (nonzero result). The program gates are
`(Fin N × Fin L) ⊕ (Fin N × Bool × Fin L)` (`main`, `tok`), the pieces are the fitting,
kind-correct elements of `(Fin N × Bool × Fin L) ⊕ (Fin N × Bool × Fin L)`. -/

set_option linter.unusedSectionVars false

namespace FilteredWords

open Finset
open scoped TensorProduct

/-- Letters of the encoding: the leaf letter of a gate, the two sum tokens, padding. -/
inductive CSym (N : ℕ) where
  | lf (g : Fin N)
  | tk (k : Bool)
  | pad
  deriving DecidableEq

namespace Circuit

variable {Var : Type*} {N : ℕ} (C : Circuit Var N)

/-- Input `k` of a sum gate (`false`: first, `true`: second); `g` itself for other gates. -/
def child (g : Fin N) (k : Bool) : Fin N :=
  match C.gate g with
  | .add i j => if k then j else i
  | _ => g

/-- Is `g` a sum gate. -/
def isAdd (g : Fin N) : Bool :=
  match C.gate g with
  | .add _ _ => true
  | _ => false

/-- Number of positions: the block length of the output gate. -/
def L : ℕ := C.len C.out

theorem L_pos : 0 < C.L := len_pos _

/-- Program gates: `inl (g, p)` is circuit gate `g` at start `p`; `inr (g, k, p)` is the token gate
of alternative `k` of the sum gate `g` at start `p`. -/
abbrev CG (N L : ℕ) := (Fin N × Fin L) ⊕ (Fin N × Bool × Fin L)

/-- Raw pieces: `inl (g, k, p)` is a piece of `main g p` (alternative `k` for sums), `inr (g, k, p)`
the token piece. -/
abbrev RawPc (N L : ℕ) := (Fin N × Bool × Fin L) ⊕ (Fin N × Bool × Fin L)

/-- The block of `g` at `p` fits into the positions. -/
def fits (g : Fin N) (p : Fin C.L) : Bool := decide (p.val + C.len g ≤ C.L)

/-- Pieces that are used: fitting, and alternative `k = true` only for sums. -/
def good : RawPc N C.L → Bool
  | .inl (g, k, p) => C.fits g p && (C.isAdd g || !k)
  | .inr (g, _, p) => C.fits g p && C.isAdd g

/-- The pieces of the program. -/
abbrev Pc := {π : RawPc N C.L // C.good π = true}

/-- The position `p + n` (or `p` if out of range, never used). -/
def sh (p : Fin C.L) (n : ℕ) : Fin C.L := if hn : p.val + n < C.L then ⟨p.val + n, hn⟩ else p

/-- Scopes: the block `[p, p + len g)` for `main g p`; the token position `p` and the padding
`[p + 1 + len (input k), p + len g)` for the token gate. -/
def scopeG : CG N C.L → Finset (Fin C.L)
  | .inl (g, p) => univ.filter (fun q => p.val ≤ q.val ∧ q.val < p.val + C.len g)
  | .inr (g, k, p) => univ.filter (fun q => q.val = p.val ∨
      (p.val + 1 + C.len (C.child g k) ≤ q.val ∧ q.val < p.val + C.len g))

/-- Owner gate of a raw piece. -/
def ownerR : RawPc N C.L → CG N C.L
  | .inl (g, _, p) => .inl (g, p)
  | .inr (g, k, p) => .inr (g, k, p)

/-- Arity of a raw piece. -/
def arityR : RawPc N C.L → ℕ
  | .inl (g, _, _) =>
      match C.gate g with
      | .leaf _ _ => 0
      | _ => 2
  | .inr _ => 0

/-- First child of a raw piece. -/
def child1R : RawPc N C.L → CG N C.L
  | .inl (g, k, p) =>
      match C.gate g with
      | .add _ _ => .inr (g, k, p)
      | .mul i _ => .inl (i, p)
      | .leaf _ _ => .inl (g, p)
  | .inr (g, k, p) => .inr (g, k, p)

/-- Second child of a raw piece. -/
def child2R : RawPc N C.L → CG N C.L
  | .inl (g, k, p) =>
      match C.gate g with
      | .add _ _ => .inl (C.child g k, C.sh p 1)
      | .mul i j => .inl (j, C.sh p (C.len i))
      | .leaf _ _ => .inl (g, p)
  | .inr (g, k, p) => .inr (g, k, p)

/-- Fixed word of a leaf piece. -/
def leafWordR : RawPc N C.L → Fin C.L → Option (CSym N)
  | .inl (g, _, p) => fun q => if q = p then some (.lf g) else none
  | .inr (g, k, p) => fun q =>
      if q = p then some (.tk k) else if q ∈ C.scopeG (.inr (g, k, p)) then some .pad else none

/-- Variables of a leaf piece (`[x]` for a variable leaf, `[]` for tokens). -/
def leafVars : RawPc N C.L → List Var
  | .inl (g, _, _) =>
      match C.gate g with
      | .leaf x _ => [x]
      | _ => []
  | .inr _ => []

/-- Rank (acyclicity witness). -/
def rankG : CG N C.L → ℕ
  | .inl (g, _) => 2 * g.val + 1
  | .inr _ => 0

/-- Weight of a leaf gate (`1` for other gates). -/
def leafWt (g : Fin N) : ℝ :=
  match C.gate g with
  | .leaf _ a => a
  | _ => 1

/-- Position-letter weights: leaf weights on leaf letters, one on tokens and padding. -/
def wt : Fin C.L → CSym N → ℝ
  | _, .lf g => C.leafWt g
  | _, _ => 1

/-- The root: the output gate at start `0`. -/
def root : CG N C.L := .inl (C.out, ⟨0, C.L_pos⟩)

/-! ### Vectors -/

/-- The exterior algebra of `F(z)^h`. -/
abbrev Ext (F : Type*) [Field F] (h : ℕ) := ExteriorAlgebra (RatFunc F) (Fin h → RatFunc F)

/-- The state space: the tensor product of `c` copies of the exterior algebra of `F(z)^h`. -/
abbrev VS (F : Type*) [Field F] (c h : ℕ) := ⨂[RatFunc F] (_ : Fin c), Ext F h

variable {F : Type*} [Field F] {c : ℕ} {r : Fin c → ℕ} (col : (j : Fin c) → Var → Fin (r j) → F)

/-- The vector of a list of variables: in factor `j`, the exterior product of the compressed
columns (to `h` rows over `F(z)`, `compressCol`) of the variables, in order. -/
noncomputable def vecOf (l : List Var) : VS F c C.h :=
  PiTensorProduct.tprod (RatFunc F)
    (fun j => (l.map (fun x => ExteriorAlgebra.ι (RatFunc F) (compressCol C.h (col j) x))).prod)

/-- **The program of the circuit application.** -/
noncomputable def prog :
    Program (RatFunc F) (VS F c C.h) (Fin C.L) (CSym N) (CG N C.L) C.Pc where
  scope := C.scopeG
  owner π := C.ownerR π.1
  arity π := C.arityR π.1
  child1 π := C.child1R π.1
  child2 π := C.child2R π.1
  leafWord π := C.leafWordR π.1
  leafVec π := C.vecOf col (C.leafVars π.1)
  unMap _ := LinearMap.id
  binMap _ := PiTensorProduct.mul
  rank := C.rankG

/-! ### Basic lemmas -/

variable {C}

theorem mem_scope_inl {g : Fin N} {p q : Fin C.L} :
    q ∈ C.scopeG (.inl (g, p)) ↔ p.val ≤ q.val ∧ q.val < p.val + C.len g := by
  simp [scopeG]

theorem mem_scope_inr {g : Fin N} {k : Bool} {p q : Fin C.L} :
    q ∈ C.scopeG (.inr (g, k, p)) ↔ q.val = p.val ∨
      (p.val + 1 + C.len (C.child g k) ≤ q.val ∧ q.val < p.val + C.len g) := by
  simp [scopeG]

theorem sh_val {p : Fin C.L} {n : ℕ} (h : p.val + n < C.L) : (C.sh p n).val = p.val + n := by
  simp [sh, h]

theorem good_inl {g : Fin N} {k : Bool} {p : Fin C.L} :
    C.good (.inl (g, k, p)) = true ↔ p.val + C.len g ≤ C.L ∧ (C.isAdd g = true ∨ k = false) := by
  simp [good, fits]

theorem good_inr {g : Fin N} {k : Bool} {p : Fin C.L} :
    C.good (.inr (g, k, p)) = true ↔ p.val + C.len g ≤ C.L ∧ C.isAdd g = true := by
  simp [good, fits]

theorem isAdd_iff {g : Fin N} : C.isAdd g = true ↔ ∃ i j, C.gate g = .add i j := by
  unfold isAdd
  split <;> simp_all

theorem child_of_add {g i j : Fin N} (hg : C.gate g = .add i j) (k : Bool) :
    C.child g k = if k then j else i := by
  simp [child, hg]

theorem child_lt {g i j : Fin N} (hg : C.gate g = .add i j) (hi : i < g) (hj : j < g)
    (k : Bool) : C.child g k < g := by
  rw [child_of_add hg]; cases k <;> simpa

theorem len_child_le {g i j : Fin N} (hg : C.gate g = .add i j) (hi : i < g) (hj : j < g)
    (k : Bool) : C.len (C.child g k) + 1 ≤ C.len g := by
  rw [len_add hg hi hj, child_of_add hg]
  cases k <;> simp <;> omega

theorem arityR_ne_one (π : RawPc N C.L) : C.arityR π ≠ 1 := by
  rcases π with ⟨g, k, p⟩ | ⟨g, k, p⟩
  · simp only [arityR]; split <;> simp
  · simp [arityR]

theorem ownerR_eq_inl {π : RawPc N C.L} {g : Fin N} {p : Fin C.L} :
    C.ownerR π = .inl (g, p) ↔ ∃ k, π = .inl (g, k, p) := by
  rcases π with ⟨g', k', p'⟩ | ⟨g', k', p'⟩ <;> simp [ownerR]

theorem ownerR_eq_inr {π : RawPc N C.L} {g : Fin N} {k : Bool} {p : Fin C.L} :
    C.ownerR π = .inr (g, k, p) ↔ π = .inr (g, k, p) := by
  rcases π with ⟨g', k', p'⟩ | ⟨g', k', p'⟩ <;> simp [ownerR]

/-! ### Well-formedness -/

variable (C) in
/-- **The program is well formed** (for a well-formed circuit). -/
theorem prog_wf (hC : C.WF) : (C.prog col).WF where
  scope_ne G := by
    rcases G with ⟨g, p⟩ | ⟨g, k, p⟩
    · refine ⟨p, ?_⟩
      have := len_pos (C := C) g
      change p ∈ C.scopeG _
      rw [mem_scope_inl]; omega
    · exact ⟨p, by change p ∈ C.scopeG _; rw [mem_scope_inr]; exact Or.inl rfl⟩
  arity_le π := by
    rcases π with ⟨⟨g, k, p⟩ | ⟨g, k, p⟩, hπ⟩
    · change C.arityR (Sum.inl (g, k, p)) ≤ 2
      simp only [arityR]; split <;> simp
    · change C.arityR (Sum.inr (g, k, p)) ≤ 2
      simp [arityR]
  leaf_dom π h0 q := by
    rcases π with ⟨⟨g, k, p⟩ | ⟨g, k, p⟩, hπ⟩
    · change C.arityR (Sum.inl (g, k, p)) = 0 at h0
      change (C.leafWordR (Sum.inl (g, k, p)) q).isSome ↔ q ∈ C.scopeG (C.ownerR (Sum.inl (g, k, p)))
      rcases hg : C.gate g with ⟨x, a⟩ | ⟨i, j⟩ | ⟨i, j⟩
      · simp only [leafWordR, ownerR, mem_scope_inl, len_leaf hg]
        by_cases hq : q = p
        · subst hq; simp
        · have : q.val ≠ p.val := fun h => hq (Fin.ext h)
          simp only [hq, ite_false, Option.isSome_none, Bool.false_eq_true, false_iff]
          omega
      · simp [arityR, hg] at h0
      · simp [arityR, hg] at h0
    · change (C.leafWordR (Sum.inr (g, k, p)) q).isSome ↔ q ∈ C.scopeG (C.ownerR (Sum.inr (g, k, p)))
      simp only [leafWordR, ownerR]
      by_cases hq : q = p
      · subst hq
        simp [mem_scope_inr]
      · by_cases hs : q ∈ C.scopeG (.inr (g, k, p)) <;> simp [hq, hs]
  un_scope π h1 := absurd h1 (C.arityR_ne_one π.1)
  bin_disj π h2 := by
    rcases π with ⟨⟨g, k, p⟩ | ⟨g, k, p⟩, hπ⟩
    · change C.arityR (Sum.inl (g, k, p)) = 2 at h2
      change Disjoint (C.scopeG (C.child1R (Sum.inl (g, k, p)))) (C.scopeG (C.child2R (Sum.inl (g, k, p))))
      rw [good_inl] at hπ
      rcases hg : C.gate g with ⟨x, a⟩ | ⟨i, j⟩ | ⟨i, j⟩
      · simp [arityR, hg] at h2
      · obtain ⟨hi, hj, -, -⟩ := hC.add g i j hg
        have hl := len_child_le hg hi hj k
        have hp1 : p.val + 1 < C.L := by have := len_pos (C := C) (C.child g k); omega
        simp only [child1R, child2R, hg]
        rw [Finset.disjoint_left]
        intro q hq1 hq2
        rw [mem_scope_inr] at hq1
        rw [mem_scope_inl, sh_val hp1] at hq2
        omega
      · obtain ⟨hi, hj, -⟩ := hC.mul g i j hg
        have hl := len_mul hg hi hj
        have hp1 : p.val + C.len i < C.L := by have := len_pos (C := C) j; omega
        simp only [child1R, child2R, hg]
        rw [Finset.disjoint_left]
        intro q hq1 hq2
        rw [mem_scope_inl] at hq1
        rw [mem_scope_inl, sh_val hp1] at hq2
        omega
    · change C.arityR (Sum.inr (g, k, p)) = 2 at h2
      simp [arityR] at h2
  bin_union π h2 := by
    rcases π with ⟨⟨g, k, p⟩ | ⟨g, k, p⟩, hπ⟩
    · change C.arityR (Sum.inl (g, k, p)) = 2 at h2
      change C.scopeG (C.child1R (Sum.inl (g, k, p))) ∪ C.scopeG (C.child2R (Sum.inl (g, k, p))) = C.scopeG (C.ownerR (Sum.inl (g, k, p)))
      rw [good_inl] at hπ
      rcases hg : C.gate g with ⟨x, a⟩ | ⟨i, j⟩ | ⟨i, j⟩
      · simp [arityR, hg] at h2
      · obtain ⟨hi, hj, -, -⟩ := hC.add g i j hg
        have hl := len_child_le hg hi hj k
        have hp1 : p.val + 1 < C.L := by have := len_pos (C := C) (C.child g k); omega
        simp only [child1R, child2R, ownerR, hg]
        ext q
        rw [Finset.mem_union, mem_scope_inr, mem_scope_inl, mem_scope_inl, sh_val hp1]
        omega
      · obtain ⟨hi, hj, -⟩ := hC.mul g i j hg
        have hl := len_mul hg hi hj
        have hp1 : p.val + C.len i < C.L := by have := len_pos (C := C) j; omega
        simp only [child1R, child2R, ownerR, hg]
        ext q
        rw [Finset.mem_union, mem_scope_inl, mem_scope_inl, mem_scope_inl, sh_val hp1]
        omega
    · change C.arityR (Sum.inr (g, k, p)) = 2 at h2
      simp [arityR] at h2
  rank1 π h1 := by
    rcases π with ⟨⟨g, k, p⟩ | ⟨g, k, p⟩, hπ⟩
    · change 1 ≤ C.arityR (Sum.inl (g, k, p)) at h1
      change C.rankG (C.child1R (Sum.inl (g, k, p))) < C.rankG (C.ownerR (Sum.inl (g, k, p)))
      rcases hg : C.gate g with ⟨x, a⟩ | ⟨i, j⟩ | ⟨i, j⟩
      · simp [arityR, hg] at h1
      · simp [child1R, ownerR, hg, rankG]
      · obtain ⟨hi, -, -⟩ := hC.mul g i j hg
        have : i.val < g.val := hi
        simp only [child1R, ownerR, hg, rankG]; omega
    · change 1 ≤ C.arityR (Sum.inr (g, k, p)) at h1
      simp [arityR] at h1
  rank2 π h2 := by
    rcases π with ⟨⟨g, k, p⟩ | ⟨g, k, p⟩, hπ⟩
    · change C.arityR (Sum.inl (g, k, p)) = 2 at h2
      change C.rankG (C.child2R (Sum.inl (g, k, p))) < C.rankG (C.ownerR (Sum.inl (g, k, p)))
      rcases hg : C.gate g with ⟨x, a⟩ | ⟨i, j⟩ | ⟨i, j⟩
      · simp [arityR, hg] at h2
      · obtain ⟨hi, hj, -, -⟩ := hC.add g i j hg
        have : (C.child g k).val < g.val := child_lt hg hi hj k
        simp only [child2R, ownerR, hg, rankG]; omega
      · obtain ⟨-, hj, -⟩ := hC.mul g i j hg
        have : j.val < g.val := hj
        simp only [child2R, ownerR, hg, rankG]; omega
    · change C.arityR (Sum.inr (g, k, p)) = 2 at h2
      simp [arityR] at h2

end Circuit

end FilteredWords
