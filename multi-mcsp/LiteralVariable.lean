module

public import LiteralForced
public import LiteralPadding

@[expose] public section
noncomputable section
namespace Multi.Hard.Literals
open Filter Multi.BudgetPins Multi.QueryTail Multi.ParityEdges

variable {u p q : ℕ → ℕ} {C : ℕ} {ε : ℝ} (out : Tables u) (bs : BudgetForest q)
  (decode : ℕ → List Bool → ℕ)

/-- Pad only for the comparison argument, then transfer back *the same
    forced budget*. Neither depth needs to be computed by a transducer. -/
theorem shorter_threshold (hC : 2 ≤ C) (small : Narrow C u) (good : ExactVariable out bs decode)
    (he : 0 < ε) (queries : ∀ᶠ j in atTop, 1 ≤ p j ∧ (p j:ℝ) ≤ ((dyadic j).n:ℝ)^(1-ε))
    (depth : ∀ᶠ j in atTop, q j ≤ p j)
    (width : ∀ᶠ j in atTop, (bs j).length ≤ C*(j+3)) (rows : Rows out p) :
    ∀ᶠ j in atTop, q j ≤ (dyadic j).b ∧ (bs j).length ≤ (dyadic j).b ∧
      q j * (bs j).length < (dyadic j).b ∧
      ⌊((dyadic j).n:ℝ)^(ε/2)⌋₊ ≤ decode j (forceBudget (blank _) (bs j)).2 := by
  have available (j) : ∃ r : List (QueryTree (dyadic j).b (p j)), q j ≤ p j →
      r.length = (bs j).length ∧
      (∀ x, output (r.map compileTree) x = output ((bs j).map compileTree) x) ∧
      ∀ a, forceBudget a r = forceBudget a (bs j) := by
    by_cases h : q j ≤ p j
    · obtain ⟨r,prop⟩ := pad_queries (bs j) h
      exact ⟨r,fun _ => prop⟩
    · exact ⟨[],fun le => (h le).elim⟩
  choose r eq using available
  have exactAt : ExactVariable out r decode := by
    filter_upwards [depth,good] with j h hj
    intro x; rw [(eq j h).2.1, hj]
  have cap : ∀ᶠ j in atTop, (r j).length ≤ C*(j+3) := by
    filter_upwards [depth,width] with j h hj
    rwa [(eq j h).1]
  filter_upwards [threshold out r decode hC small exactAt he queries cap rows,depth] with j bound h
  rw [(eq j h).1,(eq j h).2.2] at bound
  exact ⟨h.trans bound.1,bound.2.1,(Nat.mul_le_mul_right _ h).trans_lt bound.2.2.1,bound.2.2.2⟩

/-- The actual printer handles only the original budget forest of depth q;
    arbitrary scalar-row trees of the larger depth p are never queried. -/
theorem variable_E (hC : 2 ≤ C) (small : Narrow C u) (good : ExactVariable out bs decode)
    (uniform : Uniform out) (paths : LegalPaths bs) (he : 0 < ε)
    (queries : ∀ᶠ j in atTop, 1 ≤ p j ∧ (p j:ℝ) ≤ ((dyadic j).n:ℝ)^(1-ε))
    (depth : ∀ᶠ j in atTop, q j ≤ p j)
    (width : ∀ᶠ j in atTop, (bs j).length ≤ C*(j+3)) (rows : Rows out p) : HardInE := by
  obtain ⟨f,table,prints⟩ := uniform
  obtain ⟨g,printer,lists⟩ := paths
  have size := shorter_threshold out bs decode hC small good he queries depth width rows
  have reject := forced_reject out bs decode good (size.mono fun _ h => h.2.2.1)
  obtain ⟨J,fromJ⟩ := eventually_atTop.1 (lists.and size)
  have time := legal_time bs (L := 2*C) (J := J) table printer
    (fun j hj => ⟨(fromJ j hj).1,(fromJ j hj).2.1,(fromJ j hj).2.2.1⟩)
  refine selected out (J := J) hC small (forcedSwitches bs) (half_pos he) ?_ time ?_
  · filter_upwards [size,reject] with j h hj
    exact fun fit => hj (Multi.UnorderedGraphTest.fits_mono fit h.2.2.2)
  · filter_upwards [prints] with j hj
    intro x e
    change address x (f (adjacency (level (2*C) J x.length)
      (forcedSwitches bs (level (2*C) J x.length)))) = _
    rw [e]
    exact congrArg (address x) (hj (forcedSwitches bs j))

end Multi.Hard.Literals
