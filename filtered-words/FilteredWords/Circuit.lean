module

public import FilteredWords.CircuitPoly

@[expose] public section

/-! # Circuit application (note §6, last paragraph)

For a homogeneous monotone binary sum-product circuit `C` of degree `h` with nonnegative weighted
variable leaves and `c` linear matroids over one field `F` (columns `col j`), the target `C.mass col`
is the coefficient mass of the monomials of degree `h` whose occurrences are independent in every
matroid (`CircuitDefs.lean`). We build (`CircuitProgram.lean`) a decorated program over `F(z)` with
states in `V = ⨂_{j<c} ⋀(F(z)^h)` and prove:

* `prog_wf`: the program is well formed; `parseInv`: the root test (identity, "nonzero result") has
  the promise of §1 (words identify parses, `word_inj`);
* `Zacc_eq_mass`: its distinct accepted word mass `Z` equals `C.mass col`;
* explicit sizes: `3 N L` gates, at most `4 N L` pieces, `L ≤ 2 h N` positions, parses of at most
  `4 h N` nodes, and `finrank V = 2^(c h)`;
* `circuit_fpras`: the median of `n ≥ log₂(1/δ)` runs of the estimator of `MainTheorem.lean` with
  `K = 2^κ ≥ 32 · 4hN / ε²` is within `(1 ± ε) · mass` with probability at least `1 - δ`
  (from `fpras_filtered`); `circuit_application` collects everything, including exact zero.

Running time is not modelled in this project; the sizes above are the explicit size bounds
(the note's `2^{O(ch)} poly(N, 1/ε, log(2/δ))`). For `h > |Var|` the target is zero
(`mass_eq_zero_of_card_lt`, for `c ≥ 1`), as the note says; no special case is needed. -/

set_option linter.unusedSectionVars false

namespace FilteredWords

open Finset Module
open scoped TensorProduct

namespace Circuit

variable {Var : Type*} {N : ℕ} (C : Circuit Var N)
variable {F : Type*} [Field F] {c : ℕ} {r : Fin c → ℕ} (col : (j : Fin c) → Var → Fin (r j) → F)

/-! ### Sizes -/

/-- Number of program gates: `N · L` gate-start pairs and `2 N L` token gates. -/
theorem card_gates : Fintype.card (CG N C.L) = 3 * N * C.L := by
  simp only [CG, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

/-- Number of pieces. -/
theorem card_pieces_le : Fintype.card C.Pc ≤ 4 * N * C.L := by
  refine (Fintype.card_subtype_le _).trans (le_of_eq ?_)
  simp only [RawPc, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

/-- Number of positions: `L ≤ 2 h N`. -/
theorem L_le (hC : C.WF) : C.L ≤ 2 * C.h * N := by
  have h1 := len_le hC C.out
  have h2 : C.out.val + 1 ≤ N := C.out.isLt
  calc C.L = C.len C.out := rfl
    _ ≤ 2 * C.deg C.out * (C.out.val + 1) := h1
    _ ≤ 2 * C.h * N := Nat.mul_le_mul_left _ h2

instance instFiniteExt (h : ℕ) : Module.Finite (RatFunc F) (Ext F h) :=
  Module.Finite.of_basis (Pi.basisFun (RatFunc F) (Fin h)).ExteriorAlgebra

theorem finrank_Ext (h : ℕ) : finrank (RatFunc F) (Ext F h) = 2 ^ h := by
  rw [Module.finrank_eq_card_basis (Pi.basisFun (RatFunc F) (Fin h)).ExteriorAlgebra,
    Fintype.card_finset, Fintype.card_fin]

/-- The dimension of the state space: `2^(c h)`. -/
theorem finrank_VS (h : ℕ) : finrank (RatFunc F) (VS F c h) = 2 ^ (c * h) := by
  rw [finrank_piTensor, Finset.prod_const, finrank_Ext, Finset.card_univ, Fintype.card_fin,
    ← pow_mul, mul_comm]

/-- Parse sizes: every root parse has at most `4 h N` gate occurrences. -/
theorem parse_size_le (hC : C.WF) :
    ∀ τ ∈ (C.prog col).parses (C.prog_wf col hC) C.root, τ.size ≤ 4 * C.h * N := by
  intro τ hτ
  rw [Program.mem_parses] at hτ
  have h1 := size_le col hC τ hτ.1
  rw [hτ.2] at h1
  have h1' : τ.size + 1 ≤ 2 * C.L := h1
  have hL := L_le C hC
  have e : 4 * C.h * N = 2 * (2 * C.h * N) := by ring
  omega

/-- Nonnegative position weights. -/
theorem wt_nonneg (hC : C.WF) : ∀ i a, 0 ≤ C.wt i a := by
  intro i a
  cases a with
  | lf g =>
    simp only [wt, leafWt]
    split
    · rename_i x a' hg
      exact (hC.leaf g x a' hg).1
    · exact zero_le_one
  | tk k => simp [wt]
  | pad => simp [wt]

/-- For `h > |Var|` (and `c ≥ 1`) the target is zero. -/
theorem mass_eq_zero_of_card_lt [Fintype Var] (hc : 0 < c) (hlt : Fintype.card Var < C.h) :
    C.mass col = 0 := by
  classical
  unfold mass
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [ite_eq_right_iff]
  rintro ⟨hd, hI⟩
  exfalso
  have h1 := (hI ⟨0, hc⟩).1
  have : m.degree ≤ Fintype.card Var := by
    rw [Finsupp.degree_apply]
    calc ∑ i ∈ m.support, m i ≤ ∑ _i ∈ m.support, 1 := Finset.sum_le_sum fun i _ => h1 i
      _ = m.support.card := by simp
      _ ≤ Fintype.card Var := Finset.card_le_univ _
  omega

/-! ### The FPRAS -/

/-- **Circuit FPRAS** (note §6). For `0 < ε ≤ 1/2`, `δ > 0`, `K = 2^κ ≥ 32 s/ε²` with the
polynomial parse bound `s = 4 h N`, the median of `n ≥ log₂(1/δ)` independent runs of the estimator
of `MainTheorem.lean` on the circuit program is within relative error `ε` of the target mass with
probability at least `1 - δ`. -/
theorem circuit_fpras [DecidableEq Var] (hC : C.WF) {ε δ : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (κ : ℕ) (hκ : 32 * ((4 * C.h * N : ℕ) : ℝ) / ε ^ 2 ≤ (2 : ℝ) ^ κ) (hδ : 0 < δ) (n : ℕ)
    (hn : Real.logb 2 (1 / δ) ≤ n) :
    Pr (fun ω : Fin n → (C.prog col).Tape (C.prog_wf col hC) =>
      ¬ ((1 - ε) * C.mass col ≤
          median (fun i => (C.prog col).estZ (C.prog_wf col hC) C.wt κ C.root LinearMap.id (ω i)) ∧
        median (fun i => (C.prog col).estZ (C.prog_wf col hC) C.wt κ C.root LinearMap.id (ω i)) ≤
          (1 + ε) * C.mass col)) ≤ δ := by
  have := (C.prog col).fpras_filtered (C.prog_wf col hC) (C.wt_nonneg hC) (parseInv col hC)
    (4 * C.h * N) (C.parse_size_le col hC) hε hε2 κ hκ hδ n hn
  rwa [Zacc_eq_mass col hC] at this

/-- **Circuit application, collected** (note §6, last paragraph). For a well-formed circuit
(`h = C.h ≥ 1`) and `c` matroids over `F`, the program `C.prog col` over `F(z)` with states in
`V = ⨂_{j<c} ⋀(F(z)^h)`, weights `C.wt ≥ 0`, root `C.root` and root test the identity:
is well formed, satisfies the promise of §1, has distinct accepted word mass equal to the target,
has explicit polynomial size (gates, pieces, positions, parse size, `finrank V = 2^(c h)`), its
estimate is zero on a tape iff the target is zero, and the median estimator is an FPRAS. -/
theorem circuit_application [DecidableEq Var] (hC : C.WF) :
    1 ≤ C.h ∧
    (∀ i a, 0 ≤ C.wt i a) ∧
    (C.prog col).ParseInv (C.prog_wf col hC) C.root LinearMap.id ∧
    (C.prog col).Zacc (C.prog_wf col hC) C.wt C.root LinearMap.id = C.mass col ∧
    Fintype.card (CG N C.L) = 3 * N * C.L ∧
    Fintype.card C.Pc ≤ 4 * N * C.L ∧
    C.L ≤ 2 * C.h * N ∧
    (∀ τ ∈ (C.prog col).parses (C.prog_wf col hC) C.root, τ.size ≤ 4 * C.h * N) ∧
    finrank (RatFunc F) (VS F c C.h) = 2 ^ (c * C.h) ∧
    (∀ (κ : ℕ) ω, (C.prog col).estZ (C.prog_wf col hC) C.wt κ C.root LinearMap.id ω = 0 ↔
      C.mass col = 0) ∧
    (∀ {ε δ : ℝ}, 0 < ε → ε ≤ 1 / 2 → ∀ κ : ℕ,
      32 * ((4 * C.h * N : ℕ) : ℝ) / ε ^ 2 ≤ (2 : ℝ) ^ κ → 0 < δ → ∀ n : ℕ,
      Real.logb 2 (1 / δ) ≤ n →
      Pr (fun ω : Fin n → (C.prog col).Tape (C.prog_wf col hC) =>
        ¬ ((1 - ε) * C.mass col ≤
            median (fun i => (C.prog col).estZ (C.prog_wf col hC) C.wt κ C.root LinearMap.id (ω i)) ∧
          median (fun i => (C.prog col).estZ (C.prog_wf col hC) C.wt κ C.root LinearMap.id (ω i)) ≤
            (1 + ε) * C.mass col)) ≤ δ) := by
  refine ⟨h_pos hC, C.wt_nonneg hC, parseInv col hC, Zacc_eq_mass col hC, C.card_gates,
    C.card_pieces_le, C.L_le hC, C.parse_size_le col hC, finrank_VS C.h, fun κ ω => ?_,
    fun hε hε2 κ hκ hδ n hn => C.circuit_fpras col hC hε hε2 κ hκ hδ n hn⟩
  rw [← Zacc_eq_mass col hC]
  exact ((C.prog col).estimator_theorem (C.prog_wf col hC) (C.wt_nonneg hC) κ (parseInv col hC)
    (C.parse_size_le col hC)).2.2.2.2 ω

end Circuit

/-! ### A witness: the hypotheses are satisfiable -/

namespace Circuit

/-- Example: `x₀ · x₁ + x₀ · x₁` (gates `x₀`, `x₁`, a product, a sum of the product with itself),
degree `2`. -/
def example₁ : Circuit (Fin 2) 4 where
  gate := ![.leaf 0 1, .leaf 1 2, .mul 0 1, .add 2 2]
  deg := ![1, 1, 2, 2]
  out := 3

theorem example₁_wf : example₁.WF where
  leaf g x a hg := by
    fin_cases g <;> simp [example₁] at hg ⊢ <;> obtain ⟨-, rfl⟩ := hg <;> norm_num
  add g i j hg := by
    fin_cases g <;> simp_all [example₁]
    obtain ⟨rfl, rfl⟩ := hg
    decide
  mul g i j hg := by
    fin_cases g <;> simp_all [example₁]
    obtain ⟨rfl, rfl⟩ := hg
    decide

end Circuit

end FilteredWords
