module

public import FamiliesList

@[expose] public section

/-! Theorem 5 with no estimator hypothesis. The conditional answer laws are
the empirical laws of the lists returned by the Theorem 1 solver
`ProductPanel.tables`, run on the input with the pinned coordinates made
deterministic. Every use of that solver goes through `solverCall`. -/


namespace ThresholdCounting.Families
open Finset ProductPanel

variable {I : Type} {A : I → Type} [DecidableEq I] [∀ i, DecidableEq (A i)]
    [Fintype I] [∀ i, Fintype (A i)]
    {F : Type} [Fintype F] {K : F → Type} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    {J : ∀ i, K i → Type} [∀ i k, Fintype (J i k)] {d : ℕ}

/-- The answer pattern of family `i`: for each of its comparisons `k`, whether
the sum of the rational tables `f i k j` is at least the threshold `a i k`. -/
def answers (f : ∀ i k, J i k → RationalTable A d) (a : ∀ i, K i → ℚ) (i : F) :
    Word A → K i → Bool :=
  comparisons RationalTable.value (f i) (a i)

omit [DecidableEq I] in
lemma tolerance_pos {ε : ℚ} (he : 0 < ε) : 0 < tolerance I ε := by
  unfold tolerance
  positivity

omit [DecidableEq I] in
lemma tolerance_le {ε : ℚ} (he : 0 < ε) : tolerance I ε ≤ ε :=
  div_le_self he.le (by
    have : (0 : ℚ) ≤ Fintype.card I := Nat.cast_nonneg _
    linarith)

section Solver
variable (letters : ∀ i, Roster (A i)) (io : Order I) (ko : ∀ i, Order (K i))
    (js : ∀ i k, Order (J i k)) (f : ∀ i k, J i k → RationalTable A d) (a : ∀ i, K i → ℚ)
    {τ : ℚ} (hτ : 0 < τ)

/-- The only place where the Theorem 1 solver is run: family `i`, product law
`μ`, tolerance `τ`. The tables, thresholds and orders, hence the score widths
`inputBits` and the length of the returned list, do not depend on `μ`. -/
def solverCall (μ : ∀ i, A i → ℚ) (i : F) :=
  tables μ letters io (ko i) (js i) hτ (f i) (a i)

/-- The estimated law of the answers of family `i` under `μ`. -/
def callLaw (μ : ∀ i, A i → ℚ) (i : F) (o : K i → Bool) : ℚ :=
  eventFrequency (solverCall letters io ko js f a hτ μ i).1
    fun y => decide (answers f a i y = o)

/-- The estimator of Theorem 5: pin the prefix and call the solver. -/
def tableEstimator (w : ∀ i, A i → ℚ) : Estimator I A fun i => K i → Bool :=
  fun s x i => callLaw letters io ko js f a hτ (pin w s x) i

end Solver

omit [DecidableEq I] [(i : I) → DecidableEq (A i)] [Fintype I] [(i : I) → Fintype (A i)] in
lemma frequency_sum {Ω : Type} [DecidableEq Ω] {n : ℕ} (D : Fin n → Word A)
    (out : Word A → Ω) (S : Finset Ω) :
    ∑ o ∈ S, eventFrequency D (fun y => decide (out y = o)) =
      eventFrequency D fun y => decide (out y ∈ S) := by
  unfold eventFrequency
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [decide_eq_true_eq]
  rw [sum_ite_eq]

variable {letters : ∀ i, Roster (A i)} {io : Order I} {ko : ∀ i, Order (K i)}
    {js : ∀ i k, Order (J i k)} {f : ∀ i k, J i k → RationalTable A d} {a : ∀ i, K i → ℚ}
    {τ : ℚ} {w : ∀ i, A i → ℚ}

omit [Fintype F] in
/-- The solver-based estimator satisfies the hypothesis of `list_spec`, at
every prefix. -/
theorem tableEstimator_valid (hw : ∀ i a, 0 ≤ w i a) (total : ∀ i, ∑ a, w i a = 1)
    (hτ : 0 < τ) (h1 : τ ≤ 1) :
    Valid w (answers f a) (tableEstimator letters io ko js f a hτ w) τ := by
  intro s x _
  have spec (i : F) := tables_spec (pin w s x) letters io (ko i) (js i) hτ h1 (f i) (a i)
    (pin_nonneg hw s x) (pin_total total s x)
  refine ⟨fun i o => ?_, fun i S => ?_⟩
  · exact ((spec i).2.2.1 fun o' => decide (o' = o)).1.1
  · have h := ((spec i).2.2.1 fun o' => decide (o' ∈ S)).2
    have e : ∑ o ∈ S, tableEstimator letters io ko js f a hτ w s x i o =
        eventFrequency (solverCall letters io ko js f a hτ (pin w s x) i).1
          fun y => decide (answers f a i y ∈ S) :=
      frequency_sum (solverCall letters io ko js f a hτ (pin w s x) i).1 (answers f a i) S
    rw [e]
    exact h.trans (by linarith)

/-- Largest number of answer patterns of one family. -/
def patterns (K : F → Type) [∀ i, Fintype (K i)] : ℕ :=
  univ.sup fun i => 2 ^ Fintype.card (K i)

section Final
variable (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (io : Order I)
    (ko : ∀ i, Order (K i)) (js : ∀ i k, Order (J i k))
    (f : ∀ i k, J i k → RationalTable A d) (a : ∀ i, K i → ℚ) {ε : ℚ} (he : 0 < ε)

/-- The explicit list of Theorem 5 for rational-table families. -/
def tableList : Fin (listLength (patterns K) (Fintype.card F) ε) → Word A :=
  list w letters io (answers f a) (tableEstimator letters io ko js f a (tolerance_pos (I := I) he) w)
    (rate ε) (listLength (patterns K) (Fintype.card F) ε)

/-- **Theorem 5.** `H = |F|` families; family `i` has comparisons indexed by
`K i`, each a sum of rational tables of scope at most `d` against a rational
threshold, on one finite product space with rational product law `w`. The
explicit list `tableList` has `⌈8 (K + ⌈log₂ H⌉) / ε²⌉` words with
`K = maxᵢ 2^{kᵢ}`. Every word has positive probability, and for every family
the empirical law of its answers is within `ε` of the true joint law of its
answers on every event. -/
theorem family_list (hw : ∀ i a, 0 ≤ w i a) (total : ∀ i, ∑ a, w i a = 1) (h1 : ε ≤ 1) :
    let xs := tableList w letters io ko js f a he
    (∀ j, 0 < wordMass w (xs j)) ∧
      ∀ (i : F) (event : (K i → Bool) → Bool),
        |eventFrequency xs (event ∘ answers f a i) -
          eventMass w (event ∘ answers f a i)| ≤ ε := by
  refine list_spec hw total io he (fun i => ?_)
    (tableEstimator_valid hw total (tolerance_pos (I := I) he) ((tolerance_le he).trans h1))
  rw [Fintype.card_fun, Fintype.card_bool]
  exact le_sup (f := fun i => 2 ^ Fintype.card (K i)) (mem_univ i)

end Final
end ThresholdCounting.Families
