module

public import LiteralReach

@[expose] public section
namespace Multi.Hard.Path
open Multi.TM Multi.BudgetPins Multi.QueryTail

variable {X : Type} {m n b p : X → ℕ} {Γ : X → Store} {i : X → ℕ}
    {ts : ∀ z, List (QueryTree (b z) (p z))} {f : List Bool → List Bool}

/-- One scan of the chosen row, including building each input, running the
    polynomial-time listing machine, scanning the whole returned packet,
    and updating the two bit vectors and the reverse history. -/
theorem legal_row (hn : U m Γ n) (hb : U m Γ b) (hi : U m Γ i) (idx : ∀ z, i z < b z)
    (printer : Prints f) (spec : ∀ z, ListsLegal f (n z) (ts z))
    {a : ∀ z, Pins (b z)} (start : Stored m Γ (n := b) (fun z => (a z,[]))) :
    Stored m Γ (n := b) (fun z => (runRow (ts z) (i z) (a z),[])) := by
  let src := fun z => unary (b z)
  let state := fun z t => walk (lookup (ts z) (i z)) (a z,[]) t
  let v := fun z t => store (state z t)
  let r := fun y : StepsOf src => y.1
  have fuel (y : StepsOf src) : y.2.val < b y.1 := by simpa [src] using y.2.isLt
  have st : Stored (fun y : StepsOf src => m y.1) (frame Γ src v)
      (n := fun y => b y.1) (fun y => state y.1 y.2.val) := by
    apply C.acc src v
    refine (((hb.bound.add (hb.bound.add hb.bound)).pull r)).mono ?_
    intro y
    have short : (state y.1 y.2.val).2.length ≤ b y.1 :=
      (walk_length _ _ _).trans (by simpa using (fuel y).le)
    unfold v
    rw [store_len]
    exact Nat.add_le_add_left (Nat.add_le_add_left short _) _
  have input := appendBits (hn.up src v).bits ((appendBits (hi.up src v).bits
    ((st.history (hb.up src v)).cons false)).cons false)
  let query (y : StepsOf src) := lookup (ts y.1) (i y.1) (state y.1 y.2.val).2
  have packetTime := (compose printer input).congr
    (g := fun y : StepsOf src => pack (packet (query y)))
    fun y => (spec y.1).read (idx y.1) (a y.1) (fuel y)
  have body := advanceStore (q := query) (hb.up src v) st packetTime
  have final : Stored m Γ (n := b) (fun z => state z (b z)) :=
    (hb.bits.fold v start.bits body.bits).congr fun z => by simp [v]
  exact final.reset hb

/-- b bounds both loop lengths. No dimensions, trees or forced paths are
    given as advice; only the listing machine is used. -/
theorem legal_clock (hn : U m Γ n) (hb : U m Γ b) (printer : Prints f)
    (spec : ∀ z, ListsLegal f (n z) (ts z)) (depth : ∀ z, p z ≤ b z)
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
  have body := legal_row (ts := fun y : StepsOf src => ts y.1) (hn.up src v) (hb.up src v)
    (hb.bits.idx v) (fun y => by simpa [src] using y.2.isLt) printer (fun y => spec y.1) acc
  refine (hb.bits.fold v (emptyStore hb).bits body.bits).congr ?_
  intro z; simp [v,state,runRows_eq _ (depth z) (width z)]

end Multi.Hard.Path
