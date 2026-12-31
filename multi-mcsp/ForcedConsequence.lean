module

public import ForcedMachine
public import HardConsequence

@[expose] public section
noncomputable section
namespace Multi.Hard
open Filter Multi.TM Multi.BudgetPins Multi.ParityEdges
open Multi.UnorderedGraphTest (fits_mono)

variable {u p : ℕ → ℕ} {C : ℕ} {ε : ℝ} (out : Tables u) (bs : BudgetForest p)
    (decode : ℕ → List Bool → ℕ)

/-- The deterministic odd completion is rejected at the forced budget. -/
theorem forced_reject (good : ExactVariable out bs decode)
    (room : ∀ᶠ j in atTop, p j * (bs j).length < (dyadic j).b) :
    ∀ᶠ j in atTop, ¬Fits {out j (forcedSwitches bs j)} (decode j (forceBudget (blank _) (bs j)).2) := by
  filter_upwards [good,room] with j correct free
  obtain ⟨_,same,openSlot,_⟩ := common_budget_edge (bs j) free
  obtain ⟨pinned,odd⟩ := Path.odd_spec _ openSlot
  have no := (correct (forcedSwitches bs j)).trans (cover_test j (forcedSwitches bs j))
  rw [same (forcedSwitches bs j) pinned] at no
  intro fit
  exact Bool.noConfusion (odd.symm.trans (no.mp fit))

/-- Paper, uniform consequence for variable budgets with polynomial-time
    path listings. Neither the budget decoder nor a family of forced paths
    is input to the deciding machine. -/
theorem forced_E (hC : 2 ≤ C) (small : Narrow C u) (good : ExactVariable out bs decode)
    (uniform : Uniform out) (effective : EffectivePaths bs) (he : 0 < ε)
    (queries : ∀ᶠ j in atTop, 1 ≤ p j ∧ (p j:ℝ) ≤ ((dyadic j).n:ℝ)^(1-ε))
    (width : ∀ᶠ j in atTop, (bs j).length ≤ C*(j+3)) (rows : AdaptiveRows out p) : HardInE := by
  obtain ⟨f,table,prints⟩ := uniform
  obtain ⟨g,paths,lists⟩ := effective
  have size := forced_threshold out bs decode hC small good he queries width rows
  have reject := forced_reject out bs decode good (size.mono fun _ h => h.2.2.1)
  obtain ⟨J,fromJ⟩ := eventually_atTop.1 (lists.and size)
  let L := 2*C
  have hl : 1 ≤ L := by unfold L; omega
  have time := forced_time bs (L := L) (J := J) table paths
    (fun j hj => ⟨(fromJ j hj).1,(fromJ j hj).2.1,(fromJ j hj).2.2.1⟩)
  refine ⟨_,time,(ε/2)/L,by positivity,?_⟩
  have reaches := scaled hl
  filter_upwards [reaches.eventually small,reaches.eventually prints,reaches.eventually reject,
    reaches.eventually size,reaches.eventually (eventually_ge_atTop (max 3 J))]
    with m band evaluated hard growth shift
  let j := m/L
  have high : 3 ≤ j ∧ J ≤ j := max_le_iff.mp shift
  have fit : u j ≤ m := by
    calc
      u j ≤ C*(j+3) := band.2
      _ ≤ C*(j+j) := Nat.mul_le_mul_left _ (by omega)
      _ = j*L := by unfold L; ring
      _ ≤ m := Nat.div_mul_le_self _ _
  have reads (x : List Bool) (len : x.length = m) : forcedLanguage bs L J f x =
      address x (scalarBits (u j) (out j (forcedSwitches bs j))) := by
    have eq : level L J x.length = j := by rw [len,level,ite_eq_right (not_lt.mpr high.2)]
    change address x (f (adjacency (level L J x.length)
      (forcedSwitches bs (level L J x.length)))) = _
    rw [eq]
    exact congrArg (address x) (evaluated (forcedSwitches bs j))
  intro low
  have smallRow := restrict_cost band.1 fit _ _ reads low
  exact hard (fits_mono smallRow ((Nat.floor_mono (transfer hl (half_pos he) m)).trans growth.2.2.2))

end Multi.Hard
