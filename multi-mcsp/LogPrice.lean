module

public import LogStream
public import LogBest
public import HardTransducer

@[expose] public section
noncomputable section
namespace Multi.Hard.LogRows
open Multi.TM Multi.ParityEdges

variable {q : ℕ → ℕ} (bs : BudgetForest q) (C : ℕ) {X : Type} {m j seed : X → ℕ}
    {Γ : X → Store} {g : List Bool → List Bool}

/-- The budget printer is given the same literal matrix as the scalar table
    printer. Budget words are ordinary little-endian binary numerals. -/
def BudgetAt (bs : BudgetForest q) (g : List Bool → List Bool) (j : ℕ) : Prop :=
  ∀ x, g (adjacency j x) = budgetBits bs j x

private theorem length_budget (j : ℕ) (x : Cube (dyadic j).b) :
    (budgetBits bs j x).length = (bs j).length := by simp [budgetBits,output]

theorem score_word (hb : U m Γ (fun z => (dyadic (j z)).b))
    (hn : U m Γ (fun z => (dyadic (j z)).n)) (hd : U m Γ (fun z => order C (j z)))
    (pay : Bound m (fun z => count C (j z))) (hs : U m Γ seed)
    (printer : Prints g) (prints : ∀ z, BudgetAt bs g (j z))
    (width : ∀ z, (bs (j z)).length ≤ C*(j z+3)) :
    U m Γ (fun z => score bs C (j z) (seed z)) := by
  have stored := candidate_store hb hd hs pay
  have odd := stored.parityBit hb
  have adj := adjacency_word (j := j) hb hn hd hs pay
  have bits : Multi.TM.C m Γ (fun z => budgetBits bs (j z) (graph C (j z) (seed z))) :=
    (compose printer adj).congr fun z => prints z _
  have budget := rank_word bits (pay.mono (by
    intro z
    rw [length_budget,count]
    apply Nat.pow_le_pow_right (by decide)
    have h := width z
    unfold order reads
    omega))
  exact odd.number (budget.op (U.const 1) .add) (U.const 0)

/-- Polynomial scan of all seeds including comparison of the actual numeric
    budget and rejection of every even candidate. -/
theorem winner_matrix (hb : U m Γ (fun z => (dyadic (j z)).b))
    (hn : U m Γ (fun z => (dyadic (j z)).n)) (hd : U m Γ (fun z => order C (j z)))
    (total : U m Γ (fun z => count C (j z)))
    (printer : Prints g) (prints : ∀ z, BudgetAt bs g (j z))
    (width : ∀ z, (bs (j z)).length ≤ C*(j z+3)) :
    Multi.TM.C m Γ (fun z => adjacency (j z) (winner bs C (j z))) := by
  have win := best_word total (fun z => score bs C (j z)) (by
    intro Y e Δ r i lift idx
    exact score_word bs C (j := fun y => j (r y)) (lift.word hb) (lift.word hn) (lift.word hd)
      (lift.word total).bound idx printer (fun y => prints (r y)) (fun y => width (r y)))
  exact adjacency_word (j := j) hb hn hd win total.bound

end Multi.Hard.LogRows
