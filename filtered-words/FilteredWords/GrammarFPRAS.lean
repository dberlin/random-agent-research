module

public import FilteredWords.Grammar

@[expose] public section

/-! # Consequences for grammars and ROABPs (note §1, example paragraph)

* `gram_estimator`, `gram_fpras`, `gram_sampler`: the Theorem of note §1 applied to the program
  `gramProgram` of a CNF grammar with letter matrices, with target `Zgram` and `s = 2n - 1`.
* ROABPs (no grammar constraint): the grammar `allGrammar` with one nonterminal and all rules
  generates every nonempty word, so the same program counts the coefficient strings `e` (letters =
  local powers, letter matrix = coefficient matrix) with `ℓ(Coef 0 (e 0) ⋯ Coef (n-1) (e (n-1))) ≠ 0`
  (`Zroabp`); `roabp_fpras`. -/

set_option linter.unusedSectionVars false

namespace FilteredWords

open Finset

section Grammar

variable {N T : Type*} [Fintype N] [DecidableEq N] [Fintype T] [DecidableEq T]
variable {F : Type*} [Field F]
variable (Γ : CNFGrammar N T) (n d : ℕ) (Mat : Fin n → T → Matrix (Fin d) (Fin d) F)
variable {W : Type*} [AddCommGroup W] [Module F W]

/-- **Estimator for grammars** (Theorem of note §1, display (1) and exact zero, for the program
of a CNF grammar). For every accepted root word `x` (equivalently `x = w` with `w` generated and
`ℓ(∏ Mat i (w i)) ≠ 0`, `gram_mem_acc`): `E X_x = w(x)`, `E[X_x Ẑ] ≤ (1+2^{-κ})^{2n-1} w(x) Zgram`;
`X_x ≥ 0`; and on every tape `Ẑ = 0 ↔ Zgram = 0`. -/
theorem gram_estimator (hn : 0 < n) {wt : Fin n → T → ℝ} (hwt : ∀ i a, 0 ≤ wt i a) (κ : ℕ)
    (ℓ : Matrix (Fin d) (Fin d) F →ₗ[F] W) :
    (∀ x ∈ (gramProgram Γ n d Mat).acc (gramProgram_wf Γ n d Mat) (gramRoot Γ n hn) ℓ,
      Ex ((gramProgram Γ n d Mat).estX (gramProgram_wf Γ n d Mat) wt κ (gramRoot Γ n hn) x) =
        wordWeight wt x) ∧
    (∀ x ∈ (gramProgram Γ n d Mat).acc (gramProgram_wf Γ n d Mat) (gramRoot Γ n hn) ℓ,
      Ex (fun ω =>
        (gramProgram Γ n d Mat).estX (gramProgram_wf Γ n d Mat) wt κ (gramRoot Γ n hn) x ω *
          (gramProgram Γ n d Mat).estZ (gramProgram_wf Γ n d Mat) wt κ (gramRoot Γ n hn) ℓ ω) ≤
        (1 + 1 / (2 : ℝ) ^ κ) ^ (2 * n - 1) * wordWeight wt x * Zgram Γ Mat ℓ wt) ∧
    (∀ x ω, 0 ≤
      (gramProgram Γ n d Mat).estX (gramProgram_wf Γ n d Mat) wt κ (gramRoot Γ n hn) x ω) ∧
    (∀ ω, (gramProgram Γ n d Mat).estZ (gramProgram_wf Γ n d Mat) wt κ (gramRoot Γ n hn) ℓ ω = 0 ↔
      Zgram Γ Mat ℓ wt = 0) := by
  have h := (gramProgram Γ n d Mat).estimator_theorem (gramProgram_wf Γ n d Mat) hwt κ
    (gram_parseInv (gramProgram_wf Γ n d Mat) hn ℓ) (gram_size_root (gramProgram_wf Γ n d Mat) hn)
  rw [gram_Zacc_eq] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩

/-- **FPRAS for grammars**: with `2^κ ≥ 32 (2n-1)/ε²` and `m ≥ log₂(1/δ)` independent runs, the
median estimate is within relative error `ε` of `Zgram` with probability at least `1 - δ`. -/
theorem gram_fpras (hn : 0 < n) {wt : Fin n → T → ℝ} (hwt : ∀ i a, 0 ≤ wt i a)
    (ℓ : Matrix (Fin d) (Fin d) F →ₗ[F] W) {ε δ : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (κ : ℕ)
    (hκ : 32 * ((2 * n - 1 : ℕ) : ℝ) / ε ^ 2 ≤ (2 : ℝ) ^ κ) (hδ : 0 < δ) (m : ℕ)
    (hm : Real.logb 2 (1 / δ) ≤ m) :
    Pr (fun ω : Fin m → (gramProgram Γ n d Mat).Tape (gramProgram_wf Γ n d Mat) =>
      ¬ ((1 - ε) * Zgram Γ Mat ℓ wt ≤ median (fun i =>
          (gramProgram Γ n d Mat).estZ (gramProgram_wf Γ n d Mat) wt κ (gramRoot Γ n hn) ℓ (ω i)) ∧
        median (fun i =>
          (gramProgram Γ n d Mat).estZ (gramProgram_wf Γ n d Mat) wt κ (gramRoot Γ n hn) ℓ (ω i)) ≤
          (1 + ε) * Zgram Γ Mat ℓ wt)) ≤ δ := by
  have h := (gramProgram Γ n d Mat).fpras_filtered (gramProgram_wf Γ n d Mat) hwt
    (gram_parseInv (gramProgram_wf Γ n d Mat) hn ℓ) (2 * n - 1)
    (gram_size_root (gramProgram_wf Γ n d Mat) hn) hε hε2 κ hκ hδ m hm
  rwa [gram_Zacc_eq] at h

/-- **Direct sampler for grammars** (note §5): at positive `Zgram`, each accepted word `x` is
returned with probability at least `w(x)/((1+2^{-κ})^{2n-1} Zgram)`, and the total variation
distance to the normalized weights is at most `(2n-1)/2^κ`. -/
theorem gram_sampler (hn : 0 < n) {wt : Fin n → T → ℝ} (hwt : ∀ i a, 0 ≤ wt i a) (κ : ℕ)
    (ℓ : Matrix (Fin d) (Fin d) F →ₗ[F] W) (hZ : 0 < Zgram Γ Mat ℓ wt) :
    (∀ x ∈ (gramProgram Γ n d Mat).acc (gramProgram_wf Γ n d Mat) (gramRoot Γ n hn) ℓ,
      wordWeight wt x / ((1 + 1 / (2 : ℝ) ^ κ) ^ (2 * n - 1) * Zgram Γ Mat ℓ wt) ≤
        Ex (fun ω =>
          (gramProgram Γ n d Mat).estX (gramProgram_wf Γ n d Mat) wt κ (gramRoot Γ n hn) x ω /
            (gramProgram Γ n d Mat).estZ (gramProgram_wf Γ n d Mat) wt κ (gramRoot Γ n hn) ℓ ω)) ∧
    ∑ x ∈ (gramProgram Γ n d Mat).acc (gramProgram_wf Γ n d Mat) (gramRoot Γ n hn) ℓ,
      max 0 (wordWeight wt x / Zgram Γ Mat ℓ wt -
        Ex (fun ω =>
          (gramProgram Γ n d Mat).estX (gramProgram_wf Γ n d Mat) wt κ (gramRoot Γ n hn) x ω /
            (gramProgram Γ n d Mat).estZ (gramProgram_wf Γ n d Mat) wt κ (gramRoot Γ n hn) ℓ ω)) ≤
      ((2 * n - 1 : ℕ) : ℝ) / (2 : ℝ) ^ κ := by
  have h := (gramProgram Γ n d Mat).sampler_filtered (gramProgram_wf Γ n d Mat) hwt κ
    (gram_parseInv (gramProgram_wf Γ n d Mat) hn ℓ) (2 * n - 1)
    (gram_size_root (gramProgram_wf Γ n d Mat) hn)
    (by rwa [gram_Zacc_eq])
  rwa [gram_Zacc_eq] at h

end Grammar

/-! ## ROABPs: no grammar constraint -/

section ROABP

variable {T : Type*} [Fintype T] [DecidableEq T]
variable {F : Type*} [Field F]
variable {W : Type*} [AddCommGroup W] [Module F W]

/-- The grammar with one nonterminal and all binary and terminal rules. -/
def allGrammar (T : Type*) [Fintype T] : CNFGrammar Unit T := ⟨(), univ, univ, false⟩

theorem allGrammar_derives : ∀ x : List T, x ≠ [] → (allGrammar T).Derives () x
  | [], h => absurd rfl h
  | [a], _ => .term (by simp [allGrammar])
  | a :: b :: l, _ => by
      have := CNFGrammar.Derives.bin (A := ()) (B := ()) (C := ()) (u := [a]) (v := b :: l) (by simp [allGrammar])
        (CNFGrammar.Derives.term (A := ()) (by simp [allGrammar])) (allGrammar_derives (b :: l) (by simp))
      simpa using this

/-- **The ROABP target**: letters `e i ∈ T` are the local powers at position `i`, `Coef i a` the
coefficient matrix of the power `a` in layer `i`; the target is the total weight of the coefficient
strings `e` whose ordered product passes the linear test (for `ℓ` an entry after left and right
multiplication: the nonzero coefficients of the read-once oblivious algebraic branching program). -/
noncomputable def Zroabp {n d : ℕ} (Coef : Fin n → T → Matrix (Fin d) (Fin d) F)
    (ℓ : Matrix (Fin d) (Fin d) F →ₗ[F] W) (wt : Fin n → T → ℝ) : ℝ := by
  classical exact
    ∑ e ∈ univ.filter (fun e : Fin n → T => ℓ (List.ofFn fun i => Coef i (e i)).prod ≠ 0),
      ∏ i, wt i (e i)

variable {n d : ℕ} (Coef : Fin n → T → Matrix (Fin d) (Fin d) F)

theorem Zgram_allGrammar (hn : 0 < n) (ℓ : Matrix (Fin d) (Fin d) F →ₗ[F] W)
    (wt : Fin n → T → ℝ) : Zgram (allGrammar T) Coef ℓ wt = Zroabp Coef ℓ wt := by
  classical
  unfold Zgram Zroabp
  congr 1
  ext e
  have hne : List.ofFn e ≠ [] := by simp [List.ofFn_eq_nil_iff]; omega
  simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
  intro _
  exact (CNFGrammar.generates_iff_of_ne_nil hne).mpr (allGrammar_derives _ hne)

/-- The program for an ROABP: the interval program of `allGrammar` (one gate per interval). -/
abbrev roabpProgram (n d : ℕ) (Coef : Fin n → T → Matrix (Fin d) (Fin d) F) :=
  gramProgram (allGrammar T) n d Coef

theorem roabp_Zacc_eq (hn : 0 < n) (ℓ : Matrix (Fin d) (Fin d) F →ₗ[F] W) (wt : Fin n → T → ℝ) :
    (roabpProgram n d Coef).Zacc (gramProgram_wf (allGrammar T) n d Coef) wt (gramRoot (allGrammar T) n hn) ℓ =
      Zroabp Coef ℓ wt := by
  rw [gram_Zacc_eq, Zgram_allGrammar Coef hn]

/-- **FPRAS for nonzero ROABP coefficient strings.** -/
theorem roabp_fpras (hn : 0 < n) {wt : Fin n → T → ℝ} (hwt : ∀ i a, 0 ≤ wt i a)
    (ℓ : Matrix (Fin d) (Fin d) F →ₗ[F] W) {ε δ : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (κ : ℕ)
    (hκ : 32 * ((2 * n - 1 : ℕ) : ℝ) / ε ^ 2 ≤ (2 : ℝ) ^ κ) (hδ : 0 < δ) (m : ℕ)
    (hm : Real.logb 2 (1 / δ) ≤ m) :
    Pr (fun ω : Fin m → (roabpProgram n d Coef).Tape (gramProgram_wf (allGrammar T) n d Coef) =>
      ¬ ((1 - ε) * Zroabp Coef ℓ wt ≤ median (fun i =>
          (roabpProgram n d Coef).estZ (gramProgram_wf (allGrammar T) n d Coef) wt κ (gramRoot (allGrammar T) n hn) ℓ (ω i)) ∧
        median (fun i =>
          (roabpProgram n d Coef).estZ (gramProgram_wf (allGrammar T) n d Coef) wt κ (gramRoot (allGrammar T) n hn) ℓ (ω i)) ≤
          (1 + ε) * Zroabp Coef ℓ wt)) ≤ δ := by
  have h := gram_fpras (allGrammar T) n d Coef hn hwt ℓ hε hε2 κ hκ hδ m hm
  rwa [Zgram_allGrammar Coef hn] at h

/-- Exact zero for ROABPs: on every tape the estimate vanishes iff `Zroabp = 0`. -/
theorem roabp_exact_zero (hn : 0 < n) {wt : Fin n → T → ℝ} (hwt : ∀ i a, 0 ≤ wt i a) (κ : ℕ)
    (ℓ : Matrix (Fin d) (Fin d) F →ₗ[F] W) (ω : (roabpProgram n d Coef).Tape (gramProgram_wf (allGrammar T) n d Coef)) :
    (roabpProgram n d Coef).estZ (gramProgram_wf (allGrammar T) n d Coef) wt κ (gramRoot (allGrammar T) n hn) ℓ ω = 0 ↔
      Zroabp Coef ℓ wt = 0 := by
  rw [← Zgram_allGrammar Coef hn]
  exact (gram_estimator (allGrammar T) n d Coef hn hwt κ ℓ).2.2.2 ω

end ROABP

end FilteredWords
