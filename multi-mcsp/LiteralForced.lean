module

public import LiteralLanguage
public import LiteralClock

@[expose] public section
noncomputable section
namespace Multi.Hard.Literals
open Filter Multi.TM

variable {u p : ℕ → ℕ} {ε : ℝ} (bs : BudgetForest p)

def LegalPaths : Prop := ∃ f, Prints f ∧ ∀ᶠ j in atTop, Path.ListsLegal f (dyadic j).n (bs j)

/-- One polynomial-clock computation over the E envelope. Inputs shorter
    than the first guaranteed level use the fixed level J. -/
theorem legal_time {L J : ℕ} {f g : List Bool → List Bool}
    (table : Prints f) (paths : Prints g)
    (fromJ : ∀ j ≥ J, Path.ListsLegal g (dyadic j).n (bs j) ∧ p j ≤ (dyadic j).b ∧
      (bs j).length ≤ (dyadic j).b) : ETime (forcedLanguage bs L J f) := by
  let Γ := fun x : List Bool => [x]
  let j := fun x : List Bool => level L J x.length
  have good (x : List Bool) := fromJ (j x) (by unfold j level; split <;> omega)
  have input : C envelope Γ id :=
    C.pick 0 (fun _ => rfl) ((Bound.input envelope).mono fun _ => Nat.lt_two_pow_self.le)
  have idx : U envelope Γ (fun x => x.length/L) := input.length.op (U.const L) .div
  have hj : U envelope Γ j := by
    refine ((Path.Bit.lt idx (.const J)).number (.const J) idx).congr ?_
    intro x; simp [j,level]
  have pay : Bound envelope (fun x => 2^(j x + 2)) := by
    refine ((Bound.input envelope).mul (.const (2^(J+2)))).mono ?_
    intro x
    unfold envelope
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have := Nat.div_le_self x.length L
    unfold j level; split <;> omega
  have hb : U envelope Γ (fun x => (dyadic (j x)).b) :=
    (power_word (hj.op (U.const 2) .add) pay).congr fun _ => (dyadic_bits _).symm
  have hn : U envelope Γ (fun x => (dyadic (j x)).n) := by
    refine ((U.const 2).op hb .mul).congr ?_
    intro x
    change 2 * (dyadic (j x)).b = (dyadic (j x)).n
    rw [(dyadic (j x)).n_eq, dyadic_chain, Nat.add_zero]
  have pins := Path.legal_clock (ts := fun x => bs (j x)) hn hb paths (fun x => (good x).1)
    (fun x => (good x).2.1) (fun x => (good x).2.2)
  have printed := compose table (Path.forcedMatrix (j := j) hb hn pins)
  exact compile_E (read_word input printed (Bound.input envelope))

/-- Uniform consequence with correctness of the path printer required
    only along realizable paths. The decoder may be entirely nonuniform. -/
theorem legal_E {C : ℕ} (out : Tables u) (decode : ℕ → List Bool → ℕ)
    (hC : 2 ≤ C) (small : Narrow C u) (good : ExactVariable out bs decode)
    (uniform : Uniform out) (effective : LegalPaths bs) (he : 0 < ε)
    (queries : ∀ᶠ j in atTop, 1 ≤ p j ∧ (p j:ℝ) ≤ ((dyadic j).n:ℝ)^(1-ε))
    (width : ∀ᶠ j in atTop, (bs j).length ≤ C*(j+3)) (rows : Rows out p) : HardInE := by
  obtain ⟨f,table,prints⟩ := uniform
  obtain ⟨g,paths,lists⟩ := effective
  have size := threshold out bs decode hC small good he queries width rows
  have reject := forced_reject out bs decode good (size.mono fun _ h => h.2.2.1)
  obtain ⟨J,fromJ⟩ := eventually_atTop.1 (lists.and size)
  have time := legal_time bs (L := 2*C) (J := J) table paths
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
