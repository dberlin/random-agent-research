module

public import LogClock
public import HardConsequence

@[expose] public section
noncomputable section
namespace Multi.Hard
open Filter Multi.TM Multi.ParityEdges Multi.Hard.LogRows
open Multi.UnorderedGraphTest (fits_mono)

variable {u p q : ℕ → ℕ} {C : ℕ} {ε : ℝ} (out : Tables u) (bs : BudgetForest q)

/-- Unlike the effective-path case, the machine must print the actual budget
    bits, in order. There is no assumption on uniform access to the trees. -/
def UniformBudget : Prop := ∃ g, Prints g ∧ ∀ᶠ j in atTop, BudgetAt bs g j

theorem searched_cost (hc : 2 ≤ C) (small : Narrow C u)
    (good : ExactVariable out bs (fun _ => rank)) (he : 0 < ε)
    (table : ∀ᶠ j in atTop, 1 ≤ p j ∧ (p j:ℝ) ≤ ((dyadic j).n:ℝ)^(1-ε))
    (budget : ∀ᶠ j in atTop, q j ≤ C*(j+3)) (width : ∀ᶠ j in atTop, (bs j).length ≤ C*(j+3))
    (rows : AdaptiveRows out p) :
    ∀ᶠ j in atTop, ¬Fits {out j (winner bs C j)} ⌊((dyadic j).n:ℝ)^((rate ε/2)/2)⌋₊ := by
  filter_upwards [high_seed out bs hc small good he table budget width rows,good] with j high correct
  obtain ⟨seed,lt,odd,cost⟩ := high
  obtain ⟨parity,large⟩ := winner_max bs C j lt odd
  intro fit
  have even := ((correct _).trans (cover_test j _)).mp (fits_mono fit (cost.trans large))
  exact Bool.noConfusion (parity.symm.trans even)

/-- Paper, uniform consequence with O(log n) queries per budget bit. The
    recurrence enumeration is an explicit polynomial-size superset of the
    field list, and maximizing the printed budget selects a hard odd graph. -/
theorem logarithmic_E (hc : 2 ≤ C) (small : Narrow C u)
    (good : ExactVariable out bs (fun _ => rank)) (uniform : Uniform out)
    (numeric : UniformBudget bs) (he : 0 < ε)
    (table : ∀ᶠ j in atTop, 1 ≤ p j ∧ (p j:ℝ) ≤ ((dyadic j).n:ℝ)^(1-ε))
    (budget : ∀ᶠ j in atTop, q j ≤ C*(j+3)) (width : ∀ᶠ j in atTop, (bs j).length ≤ C*(j+3))
    (rows : AdaptiveRows out p) : HardInE := by
  obtain ⟨f,tablePrinter,prints⟩ := uniform
  obtain ⟨g,budgetPrinter,amounts⟩ := numeric
  obtain ⟨J,fromJ⟩ := eventually_atTop.1 (amounts.and width)
  let L := 2*C
  have hl : 1 ≤ L := by unfold L; omega
  let a := (rate ε/2)/2
  have ha : 0 < a := half_pos (half_pos (rate_positive he))
  have time := search_time bs C L J tablePrinter budgetPrinter fromJ
  have prices := searched_cost out bs hc small good he table budget width rows
  refine ⟨_,time,a/L,by positivity,?_⟩
  have reaches := scaled hl
  filter_upwards [reaches.eventually small,reaches.eventually prints,reaches.eventually prices,
    reaches.eventually (eventually_ge_atTop (max 3 J))] with m band evaluated hard shift
  let j := m/L
  have high : 3 ≤ j ∧ J ≤ j := max_le_iff.mp shift
  have fit : u j ≤ m := by
    calc
      u j ≤ C*(j+3) := band.2
      _ ≤ C*(j+j) := Nat.mul_le_mul_left _ (by omega)
      _ = j*L := by unfold L; ring
      _ ≤ m := Nat.div_mul_le_self _ _
  have reads (x : List Bool) (len : x.length = m) : searched bs C L J f x =
      address x (scalarBits (u j) (out j (winner bs C j))) := by
    have eq : level L J x.length = j := by rw [len,level,ite_eq_right (not_lt.mpr high.2)]
    change address x (f (adjacency (level L J x.length)
      (winner bs C (level L J x.length)))) = _
    rw [eq]
    exact congrArg (address x) (evaluated (winner bs C j))
  intro low
  have smallRow := restrict_cost band.1 fit _ _ reads low
  exact hard (fits_mono smallRow (Nat.floor_mono (transfer hl ha m)))

end Multi.Hard
