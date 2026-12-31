module

public import LiteralThreshold

@[expose] public section
noncomputable section
namespace Multi.Hard.Literals
open Filter Multi.ParityEdges Multi.BudgetPins
open Multi.UnorderedGraphTest (fits_mono)

variable {u p : ℕ → ℕ} {C : ℕ} {ε : ℝ} (out : Tables u)

/-- A uniform deciding machine, fixed on *all* inputs, suffices if on
    large sizes it reads the chosen table. This is not an algorithm with
    the choice of switch word as an extra input. -/
theorem selected {J : ℕ} {a : ℝ} (hC : 2 ≤ C) (small : Narrow C u)
    (choice : ∀ j, Cube (dyadic j).b) (ha : 0 < a)
    (high : ∀ᶠ j in atTop, ¬Fits {out j (choice j)} ⌊((dyadic j).n:ℝ)^a⌋₊)
    {L : List Bool → Bool} (time : ETime L)
    (behavior : ∀ᶠ j in atTop, ∀ x : List Bool, level (2*C) J x.length = j →
      L x = address x (scalarBits (u j) (out j (choice j)))) : HardInE := by
  let D := 2*C
  have hd : 1 ≤ D := by unfold D; omega
  refine ⟨_,time,a/D,by positivity,?_⟩
  have reaches := scaled hd
  filter_upwards [reaches.eventually small,reaches.eventually behavior,reaches.eventually high,
    reaches.eventually (eventually_ge_atTop (max 3 J))] with m band evaluated hard shift
  let j := m/D
  have enough : 3 ≤ j ∧ J ≤ j := max_le_iff.mp shift
  have fit : u j ≤ m := by
    calc
      u j ≤ C*(j+3) := band.2
      _ ≤ C*(j+j) := Nat.mul_le_mul_left _ (by omega)
      _ = j*D := by unfold D; ring
      _ ≤ m := Nat.div_mul_le_self _ _
  have readTable (x : List Bool) (len : x.length = m) : L x =
      address x (scalarBits (u j) (out j (choice j))) := by
    exact evaluated x (by rw [len,level,ite_eq_right (not_lt.mpr enough.2)])
  intro low
  exact hard (fits_mono (restrict_cost band.1 fit _ _ readTable low)
    (Nat.floor_mono (transfer hd ha m)))

/-- The scalar-row witnesses are mathematical only. Exactly the two
    transducers from the paper are used: graph-to-table, and path-to-query. -/
theorem forced_E (bs : BudgetForest p) (decode : ℕ → List Bool → ℕ)
    (hC : 2 ≤ C) (small : Narrow C u) (good : ExactVariable out bs decode)
    (uniform : Uniform out) (effective : EffectivePaths bs) (he : 0 < ε)
    (queries : ∀ᶠ j in atTop, 1 ≤ p j ∧ (p j:ℝ) ≤ ((dyadic j).n:ℝ)^(1-ε))
    (width : ∀ᶠ j in atTop, (bs j).length ≤ C*(j+3)) (rows : Rows out p) : HardInE := by
  obtain ⟨f,table,prints⟩ := uniform
  obtain ⟨g,paths,lists⟩ := effective
  have size := threshold out bs decode hC small good he queries width rows
  have reject := forced_reject out bs decode good (size.mono fun _ h => h.2.2.1)
  obtain ⟨J,fromJ⟩ := eventually_atTop.1 (lists.and size)
  have time := forced_time bs (L := 2*C) (J := J) table paths
    (fun j hj => ⟨(fromJ j hj).1,(fromJ j hj).2.1,(fromJ j hj).2.2.1⟩)
  refine selected out (J := J) hC small (forcedSwitches bs) (half_pos he) ?_ time ?_
  · filter_upwards [size,reject] with j h hj
    exact fun fit => hj (fits_mono fit h.2.2.2)
  · filter_upwards [prints] with j hj
    intro x e
    change address x (f (adjacency (level (2*C) J x.length)
      (forcedSwitches bs (level (2*C) J x.length)))) = _
    rw [e]
    exact congrArg (address x) (hj (forcedSwitches bs j))

end Multi.Hard.Literals
