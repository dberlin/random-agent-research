module

public import ForcedScan
public import HardTransducer

@[expose] public section
namespace Multi.Hard.Path
open Multi.TM Multi.BudgetPins Multi.QueryTail

/-- An input consists of two delimited unary words (graph size, row index)
    followed by the unpadded reverse prefix of answers already seen. -/
def request (n i : ℕ) (h : List Bool) := unary n ++ false :: (unary i ++ false :: h)

def ListsAt {b p : ℕ} (f : List Bool → List Bool) (n : ℕ) (ts : List (QueryTree b p)) : Prop :=
  ∀ i, i < b → ∀ history : List Bool, history.length ≤ b →
    f (request n i history) = pack (packet (lookup ts i history))

variable {X : Type} {m n b p : X → ℕ} {Γ : X → Store} {i : X → ℕ}
    {ts : ∀ z, List (QueryTree (b z) (p z))} {f : List Bool → List Bool}

/-- Follow just one path per tree. At most b actual transducer calls are
    executed, and every new answer uses the compiled literal scan. -/
theorem rowClock (hn : U m Γ n) (hb : U m Γ b) (hi : U m Γ i) (idx : ∀ z, i z < b z)
    (printer : Prints f) (spec : ∀ z, ListsAt f (n z) (ts z))
    {a : ∀ z, Pins (b z)} (start : Stored m Γ (n := b) (fun z => (a z,[]))) :
    Stored m Γ (n := b) (fun z => (runRow (ts z) (i z) (a z),[])) := by
  let src := fun z => unary (b z)
  let state := fun z t => walk (lookup (ts z) (i z)) (a z,[]) t
  let v := fun z t => store (state z t)
  let r := fun y : StepsOf src => y.1
  have fuel (y : StepsOf src) : y.2.val < b y.1 := by simpa [src] using y.2.isLt
  have short (y : StepsOf src) : (state y.1 y.2.val).2.length ≤ b y.1 := by
    refine (walk_length _ _ _).trans ?_
    simpa using (fuel y).le
  have size := hb.bound.add (hb.bound.add hb.bound)
  have st : Stored (fun y : StepsOf src => m y.1) (frame Γ src v)
      (n := fun y => b y.1) (fun y => state y.1 y.2.val) := by
    apply C.acc src v
    refine (size.pull r).mono ?_
    intro y
    unfold v
    rw [store_len]
    exact Nat.add_le_add_left (Nat.add_le_add_left (short y) _) _
  have input := appendBits (hn.up src v).bits ((appendBits (hi.up src v).bits
    ((st.history (hb.up src v)).cons false)).cons false)
  let query (y : StepsOf src) := lookup (ts y.1) (i y.1) (state y.1 y.2.val).2
  have response := (compose printer input).congr
    (g := fun y : StepsOf src => pack (packet (query y)))
    fun y => spec y.1 (i y.1) (idx y.1) _ (short y)
  have body := advanceStore (q := query) (hb.up src v) st response
  have final : Stored m Γ (n := b) (fun z => state z (b z)) :=
    (hb.bits.fold v start.bits body.bits).congr fun z => by simp [v]
  exact final.reset hb

/-- Neither the query depth nor the budget width is passed to the machine.
    Both loops are clocked by b, stuttering at missing rows and leaves. -/
theorem budgetClock (hn : U m Γ n) (hb : U m Γ b) (printer : Prints f)
    (spec : ∀ z, ListsAt f (n z) (ts z)) (depth : ∀ z, p z ≤ b z)
    (width : ∀ z, (ts z).length ≤ b z) :
    Stored m Γ (n := b) (fun z => ((forceBudget (blank _) (ts z)).1,[])) := by
  let src := fun z => unary (b z)
  let state := fun z t => runRows (ts z) (blank _) t
  let v := fun z t => store (state z t,[])
  have acc : Stored (fun y : StepsOf src => m y.1) (frame Γ src v)
      (n := fun y => b y.1) (fun y => (state y.1 y.2.val,[])) := by
    apply C.acc src v
    refine ((hb.bound.add hb.bound).pull (fun y : StepsOf src => y.1)).mono ?_
    intro y; simp [v,store_len]
  have body := rowClock (ts := fun y : StepsOf src => ts y.1) (hn.up src v) (hb.up src v)
    (hb.bits.idx v) (fun y => by simpa [src] using y.2.isLt) printer (fun y => spec y.1) acc
  refine (hb.bits.fold v (emptyStore hb).bits body.bits).congr ?_
  intro z; simp [v,state,runRows_eq _ (depth z) (width z)]

end Multi.Hard.Path
