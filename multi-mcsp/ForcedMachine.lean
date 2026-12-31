module

public import ForcedLower
public import ForcedMatrix
public import ForcedClock
public import HardMachine

@[expose] public section
noncomputable section
namespace Multi.Hard
open Filter Multi.TM Multi.BudgetPins Multi.ParityEdges

variable {p : ℕ → ℕ} (bs : BudgetForest p)

/-- The path machine is independent of the graph size, depth, and budget
    width. On a branch it lists all literals of that particular query. -/
def EffectivePaths : Prop := ∃ f, Prints f ∧ ∀ᶠ j in atTop, Path.ListsAt f (dyadic j).n (bs j)

def forcedSwitches (j : ℕ) : Cube (dyadic j).b :=
  Path.oddCompletion (forceBudget (blank _) (bs j)).1

/-- A fixed lower cutoff handles finitely many exceptional sizes. It is not
    a schedule: all large input lengths use exactly floor(m/L). -/
def level (L J m : ℕ) := if m/L < J then J else m/L

def forcedLanguage (L J : ℕ) (f : List Bool → List Bool) (x : List Bool) : Bool :=
  let j := level L J x.length
  address x (f (adjacency j (forcedSwitches bs j)))

private theorem level_word (L J : ℕ) : U envelope (fun x => [x])
    (fun x => (dyadic (level L J x.length)).b) := by
  have input : C envelope (fun x => [x]) id :=
    C.pick 0 (fun _ => rfl) ((Bound.input envelope).mono fun _ => Nat.lt_two_pow_self.le)
  have idx : U envelope (fun x => [x]) (fun x => x.length/L) := input.length.op (U.const L) .div
  have h : U envelope (fun x => [x]) (fun x => level L J x.length) := by
    refine ((Path.Bit.lt idx (.const J)).number (.const J) idx).congr ?_
    intro x; simp [level]
  have exp : U envelope (fun x => [x]) (fun x => level L J x.length + 2) := h.op (.const 2) .add
  have pay : Bound envelope (fun x => 2^(level L J x.length + 2)) := by
    refine ((Bound.input envelope).mul (.const (2^(J+2)))).mono ?_
    intro x
    unfold envelope
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have := Nat.div_le_self x.length L
    unfold level; split <;> omega
  exact (power_word exp pay).congr fun _ => (dyadic_bits _).symm

/-- `bs` only occurs in the specification. The executable term uses the two
    finite transducers and the fixed integers L,J, never an oracle for a tree. -/
theorem forced_time {L J : ℕ} {f g : List Bool → List Bool}
    (table : Prints f) (paths : Prints g)
    (fromJ : ∀ j ≥ J, Path.ListsAt g (dyadic j).n (bs j) ∧ p j ≤ (dyadic j).b ∧
      (bs j).length ≤ (dyadic j).b) : ETime (forcedLanguage bs L J f) := by
  let j := fun x : List Bool => level L J x.length
  have good (x : List Bool) := fromJ (j x) (by unfold j level; split <;> omega)
  have hb := level_word L J
  have hn : U envelope (fun x => [x]) (fun x => (dyadic (j x)).n) := by
    refine ((U.const 2).op hb .mul).congr ?_
    intro x
    change 2 * (dyadic (j x)).b = (dyadic (j x)).n
    rw [(dyadic (j x)).n_eq, dyadic_chain, Nat.add_zero]
  have pins := Path.budgetClock (ts := fun x => bs (j x)) hn hb paths (fun x => (good x).1)
    (fun x => (good x).2.1) (fun x => (good x).2.2)
  have printed := compose table (Path.forcedMatrix (j := j) hb hn pins)
  have input : C envelope (fun x => [x]) id :=
    C.pick 0 (fun _ => rfl) ((Bound.input envelope).mono fun _ => Nat.lt_two_pow_self.le)
  exact compile_E (read_word input printed (Bound.input envelope))

end Multi.Hard
