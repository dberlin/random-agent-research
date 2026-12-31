module

public import MixedClockEst
public import ClockCompress
public import FamiliesClock

@[expose] public section

/-!
# The instrumented recursion of Theorem 6

`cmSel` is the instrumented twin of `mSel`: at every node the list length and the accuracies
are computed (`compressionSetup`, one more division for the child accuracy), the selection is run with
`cgselect` on the stored tests; children are estimated by the mean algorithm (`ctermEst`) at
fuel `0` and by the recursive list and `cempEst` otherwise.

`cmSel_val`: for stored tests representing the tests of `mSel`, the value is the list of `mSel`.
-/


namespace ThresholdCounting.Mixed
open Counted Finset ParityScope ProductPanel

variable {I J M R0 : Type} [Fintype I] [DecidableEq I] [Fintype J] [Fintype M] [DecidableEq M]
variable (io : Order I) (jo : Order J) (mo : Order M) {R : ℕ}

/-- The stored tests as a tester over supported words (values are not used by the selection). -/
def ctester (p : I → ℚ) : Tester (Sup p) (MT R0 I M) where
  val _ _ := 0
  chd t S x y := tchild t S (emb x) (emb y)

/-- Instrumented child over supported words. -/
def cchd' (p : I → ℚ) (t : MT R0 I M) (S : Finset I) (x y : Word (Sup p)) : Counted (MT R0 I M) :=
  cchild io mo t S (emb x) (emb y)

/-- A row of the supported product law. Store the original probability for
mean requests, its complement for draws and the ordered positive support. -/
abbrev LawBank {I : Type} (p : I → ℚ) := ∀ i, ℚ × ℚ × Roster (Sup p i)

def lawSpec {I : Type} {p : I → ℚ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) : LawBank p :=
  fun i => (p i, 1 - p i, letters hp i)

/-- At most four accesses to a possibly pinned probability, two subtractions
(including the one inside `letters`), two positivity comparisons and the
construction of the at-most-two-letter roster. -/
def lawCell {I : Type} {p : I → ℚ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (n : ℕ) (i : I) :
    Counted (Option (ℚ × ℚ × Roster (Sup p i))) :=
  ⟨some (lawSpec hp i), 4 * (4 * n + 4) + 8 + 2 * opCost 1 (p i) +
    opCost 0 (1 - p i) + opCost 0 (p i)⟩

def prepareLaw {I : Type} [DecidableEq I] (io : Order I) {p : I → ℚ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) : Counted (LawBank p) :=
  let rows := Families.cfillD (Q := fun i => Option (ℚ × ℚ × Roster (Sup p i)))
    (lawCell hp io.items.length) (fun _ => none) io.items
  have full (i) : (rows.val i).isSome := by
    simp only [rows, Families.cfillD_val, lawCell, Option.isSome_some]
  ⟨fun i => (rows.val i).get (full i), rows.cost⟩

lemma prepareLaw_val {I : Type} [DecidableEq I] (io : Order I) {p : I → ℚ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) : (prepareLaw io hp).val = lawSpec hp := by
  funext i
  apply Option.some.inj
  simp only [prepareLaw, Option.some_get, Families.cfillD_val, lawCell]

/-- Row fetches in the initial word bank and the coordinate candidate sets. -/
abbrev rosterReads (n m : ℕ) := n * n * (m + 1)

/-- Instrumented `mSel`. -/
def cmSel (O : MeanOracle R) (reval : R0 → J → Bits I → Counted ℚ) (ex : Finset M)
    {p : I → ℚ} (law : LawBank p) :
    (n : ℕ) → (ρ : ℚ) → 0 < ρ → {U : Type} → (us : Roster U) → (U → MT R0 I M) →
    Counted (Fin (count io.items.length us.items.length ρ) → Word (Sup p))
  | 0, ρ, hρ, _, us, tests => do
    tick (compressionSetup io.items.length us.items.length ρ +
      rosterReads io.items.length (count io.items.length us.items.length ρ))
    cgselect (cchd' io mo p)
      (ctermEst io jo mo O reval ex (fun i => (law i).1) (ProductPanel.budget io.items.length us.items.length ρ))
      (fun i a => if a.val then (law i).1 else (law i).2.1) (fun i => (law i).2.2) io ρ hρ us tests
  | n+1, ρ, hρ, _, us, tests => do
    tick (compressionSetup io.items.length us.items.length ρ +
      opCost (ProductPanel.budget io.items.length us.items.length ρ) 2 +
      rosterReads io.items.length (count io.items.length us.items.length ρ))
    cgselect (cchd' io mo p)
      (fun t => do
        let sub ← cmSel O reval ex law n (ProductPanel.budget io.items.length us.items.length ρ / 2)
          (_root_.half_pos (budget_pos (roster_pos us) hρ)) single (fun _ => t)
        cempEst io jo mo reval (ProductPanel.budget io.items.length us.items.length ρ) sub t)
      (fun i a => if a.val then (law i).1 else (law i).2.1) (fun i => (law i).2.2) io ρ hρ us tests

theorem cmSel_val (O : MeanOracle R) {F0 : R0 → Test I J M}
    {reval : R0 → J → Bits I → Counted ℚ}
    (hr : ∀ r j y, (reval r j y).val = ((F0 r).tab j).angle y) (ex : Finset M)
    {p : I → ℚ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (n : ℕ) :
    ∀ (ρ : ℚ) (hρ : 0 < ρ) {U : Type} (us : Roster U) (tests : U → Test I J M)
      (ttests : U → MT R0 I M), (∀ u, Rep F0 (ttests u) (tests u)) →
      (cmSel io jo mo O reval ex (lawSpec hp) n ρ hρ us ttests).val = mSel O io mo ex hp n ρ hρ us tests := by
  induction n with
  | zero =>
    intro ρ hρ U us tests ttests hrep
    rw [cmSel, mSel_zero]
    simp only [bind_val, tick]
    rw [cgselect_val (ctester p) (cchd' io mo p) (fun _ _ _ _ => rfl)]
    refine gselect_congr _ _ _ _ _ _ _ _ _ _ _ _ fun u S x y => ?_
    exact ctermEst_val io jo mo O hr ((hrep u).child S (emb x) (emb y)) ex p _
  | succ n ih =>
    intro ρ hρ U us tests ttests hrep
    rw [cmSel, mSel_succ]
    simp only [bind_val, tick]
    rw [cgselect_val (ctester p) (cchd' io mo p) (fun _ _ _ _ => rfl)]
    refine gselect_congr _ _ _ _ _ _ _ _ _ _ _ _ fun u S x y => ?_
    have hc := (hrep u).child S (emb x) (emb y)
    simp only [bind_val]
    change (cempEst io jo mo reval _ _ (tchild (ttests u) S (emb x) (emb y))).val =
      empEst _ _ ((tests u).child ⟨S, emb x, emb y⟩)
    rw [cempEst_val io jo mo hr hc]
    congr 1
    exact ih _ _ single (fun _ => (tests u).child ⟨S, emb x, emb y⟩) _ (fun _ => hc)

end ThresholdCounting.Mixed
