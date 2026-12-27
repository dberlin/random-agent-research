module

public import MixedClockEst
public import ClockCompress

@[expose] public section

/-!
# The instrumented recursion of Theorem 6

`cmSel` is the instrumented twin of `mSel`: at every node the list length and the accuracies
are computed (`paramCost`, one more division for the child accuracy), the selection is run with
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

/-- Instrumented `mSel`. -/
def cmSel (O : MeanOracle R) (reval : R0 → J → Bits I → Counted ℚ) (ex : Finset M)
    {p : I → ℚ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    (n : ℕ) → (ρ : ℚ) → 0 < ρ → {U : Type} → (us : Roster U) → (U → MT R0 I M) →
    Counted (Fin (count io.items.length us.items.length ρ) → Word (Sup p))
  | 0, ρ, hρ, _, us, tests => do
    tick (paramCost io.items.length us.items.length ρ)
    cgselect (cchd' io mo p)
      (ctermEst io jo mo O reval ex p (ProductPanel.budget io.items.length us.items.length ρ))
      (supWeight p) (letters hp) io ρ hρ us tests
  | n+1, ρ, hρ, _, us, tests => do
    tick (paramCost io.items.length us.items.length ρ +
      opCost (ProductPanel.budget io.items.length us.items.length ρ) 2)
    cgselect (cchd' io mo p)
      (fun t => do
        let sub ← cmSel O reval ex hp n (ProductPanel.budget io.items.length us.items.length ρ / 2)
          (_root_.half_pos (budget_pos (roster_pos us) hρ)) single (fun _ => t)
        cempEst io jo mo reval (ProductPanel.budget io.items.length us.items.length ρ) sub t)
      (supWeight p) (letters hp) io ρ hρ us tests

theorem cmSel_val (O : MeanOracle R) {F0 : R0 → Test I J M}
    {reval : R0 → J → Bits I → Counted ℚ}
    (hr : ∀ r j y, (reval r j y).val = ((F0 r).tab j).angle y) (ex : Finset M)
    {p : I → ℚ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (n : ℕ) :
    ∀ (ρ : ℚ) (hρ : 0 < ρ) {U : Type} (us : Roster U) (tests : U → Test I J M)
      (ttests : U → MT R0 I M), (∀ u, Rep F0 (ttests u) (tests u)) →
      (cmSel io jo mo O reval ex hp n ρ hρ us ttests).val = mSel O io mo ex hp n ρ hρ us tests := by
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
