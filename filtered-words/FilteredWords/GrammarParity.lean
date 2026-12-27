module

public import FilteredWords.GrammarFPRAS

@[expose] public section

/-! # Path sums and the parity test (note §1, example paragraph)

The entry `(s, f)` of an ordered product of matrices is the sum over paths `s = p 0 → p 1 → ⋯ →
p n = f` of the product of the step weights (`ofFn_prod_apply`): the test "entry `(s, f)` of the
product is nonzero" asks for a nonzero **sum of path weights of a multiplicity automaton**. Over
the binary field with `0/1` transition matrices the entry is the number of accepting paths mod 2
(`parity_entry_ne_zero_iff`), so the grammar target with this test counts the generated words with
an **odd** number of accepting paths (`Zgram_parity`), and the FPRAS applies (`parity_fpras`). -/

set_option linter.unusedSectionVars false

namespace FilteredWords

open Finset

section PathSum

variable {R : Type*} [CommSemiring R] {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- **Path expansion of an entry of an ordered matrix product.** -/
theorem ofFn_prod_apply : ∀ {n : ℕ} (A : Fin n → Matrix Q Q R) (s f : Q),
    (List.ofFn A).prod s f = ∑ p : Fin (n + 1) → Q,
      if p 0 = s ∧ p (Fin.last n) = f then ∏ i : Fin n, A i (p i.castSucc) (p i.succ) else 0
  | 0, A, s, f => by
      rw [← (Equiv.funUnique (Fin 1) Q).symm.sum_comp]
      by_cases h : s = f
      · subst h; simp
      · simp only [List.ofFn_zero, List.prod_nil, Matrix.one_apply, h, ite_false]
        refine (Finset.sum_eq_zero (fun q _ => ?_)).symm
        simp only [Equiv.funUnique_symm_apply, Fin.last]
        split_ifs with hq
        · exact absurd (hq.1.symm.trans hq.2) h
        · rfl
  | n + 1, A, s, f => by
      rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
      simp_rw [ofFn_prod_apply (fun i => A i.succ), Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_rhs => rw [← (Fin.consEquiv fun _ => Q).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.prod_univ_succ,
        Fin.castSucc_zero, Fin.cons_succ, ← Fin.succ_castSucc, ← Fin.succ_last]
      simp [mul_ite, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']

end PathSum

section Parity

variable {d n : ℕ} {T : Type*} [Fintype T] [DecidableEq T]

/-- The `0/1` matrix of a transition relation over the binary field. -/
def adjMat (δ : Fin d → Fin d → Bool) : Matrix (Fin d) (Fin d) (ZMod 2) :=
  fun q q' => if δ q q' = true then 1 else 0

/-- The test "entry `(s, f)` is nonzero" as a linear map. -/
def entryLM (s f : Fin d) : Matrix (Fin d) (Fin d) (ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun M := M s f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Number of accepting paths `s → ⋯ → f` of the (position-dependent) automaton `δ` on `w`. -/
def numPaths (δ : Fin n → T → Fin d → Fin d → Bool) (s f : Fin d) (w : Fin n → T) : ℕ :=
  (univ.filter (fun p : Fin (n + 1) → Fin d => p 0 = s ∧ p (Fin.last n) = f ∧
    ∀ i : Fin n, δ i (w i) (p i.castSucc) (p i.succ) = true)).card

theorem parity_entry (δ : Fin n → T → Fin d → Fin d → Bool) (s f : Fin d) (w : Fin n → T) :
    entryLM s f (List.ofFn fun i => adjMat (δ i (w i))).prod = (numPaths δ s f w : ZMod 2) := by
  change (List.ofFn fun i => adjMat (δ i (w i))).prod s f = _
  rw [ofFn_prod_apply]
  simp only [adjMat, numPaths]
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Finset.prod_boole]
  by_cases h1 : p 0 = s <;> by_cases h2 : p (Fin.last n) = f <;>
    by_cases h3 : ∀ i : Fin n, δ i (w i) (p i.castSucc) (p i.succ) = true <;> simp [h1, h2, h3]

/-- **Parity test**: over the binary field, the entry `(s, f)` of the product of the `0/1`
transition matrices is nonzero iff the number of accepting paths is odd. -/
theorem parity_entry_ne_zero_iff (δ : Fin n → T → Fin d → Fin d → Bool) (s f : Fin d)
    (w : Fin n → T) :
    entryLM s f (List.ofFn fun i => adjMat (δ i (w i))).prod ≠ 0 ↔ Odd (numPaths δ s f w) := by
  rw [parity_entry, Ne, ZMod.natCast_eq_zero_iff_even, Nat.not_even_iff_odd]

variable {N : Type*} [Fintype N] [DecidableEq N]

open Classical in
/-- The grammar target with the parity test counts the generated words with an odd number of
accepting paths (the outer grammar membership stays existential). -/
theorem Zgram_parity (Γ : CNFGrammar N T) (δ : Fin n → T → Fin d → Fin d → Bool) (s f : Fin d)
    (wt : Fin n → T → ℝ) :
    Zgram Γ (fun i a => adjMat (δ i a)) (entryLM s f) wt =
      ∑ w ∈ univ.filter (fun w : Fin n → T => Γ.Generates (List.ofFn w) ∧ Odd (numPaths δ s f w)),
        ∏ i, wt i (w i) := by
  unfold Zgram
  congr 1
  ext w
  simp only [mem_filter, mem_univ, true_and]
  rw [parity_entry_ne_zero_iff]

/-- **FPRAS for generated words with an odd number of accepting paths.** -/
theorem parity_fpras (Γ : CNFGrammar N T) (δ : Fin n → T → Fin d → Fin d → Bool) (s f : Fin d)
    (hn : 0 < n) {wt : Fin n → T → ℝ} (hwt : ∀ i a, 0 ≤ wt i a) {ε δ' : ℝ} (hε : 0 < ε)
    (hε2 : ε ≤ 1 / 2) (κ : ℕ) (hκ : 32 * ((2 * n - 1 : ℕ) : ℝ) / ε ^ 2 ≤ (2 : ℝ) ^ κ)
    (hδ : 0 < δ') (m : ℕ) (hm : Real.logb 2 (1 / δ') ≤ m) :
    Pr (fun ω : Fin m → (gramProgram Γ n d (fun i a => adjMat (δ i a))).Tape
        (gramProgram_wf Γ n d _) =>
      ¬ ((1 - ε) * Zgram Γ (fun i a => adjMat (δ i a)) (entryLM s f) wt ≤ median (fun i =>
          (gramProgram Γ n d (fun i a => adjMat (δ i a))).estZ (gramProgram_wf Γ n d _) wt κ
            (gramRoot Γ n hn) (entryLM s f) (ω i)) ∧
        median (fun i =>
          (gramProgram Γ n d (fun i a => adjMat (δ i a))).estZ (gramProgram_wf Γ n d _) wt κ
            (gramRoot Γ n hn) (entryLM s f) (ω i)) ≤
          (1 + ε) * Zgram Γ (fun i a => adjMat (δ i a)) (entryLM s f) wt)) ≤ δ' :=
  gram_fpras Γ n d _ hn hwt (entryLM s f) hε hε2 κ hκ hδ m hm

end Parity

end FilteredWords
