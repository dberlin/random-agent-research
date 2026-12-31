module

public import LogClock

@[expose] public section
noncomputable section
namespace Multi.Hard.Numeric
open Multi.TM Multi.Hard.Path Multi.ParityEdges Multi.Hard.LogRows

variable (g : List Bool → List Bool) (K : ℕ)

/-- The length of a binary numeral may vary, even at one fixed graph
    size. A missing high bit is false. The numeric oracle here is exactly
    the printed output of the reduction on the candidate adjacency word. -/
def Short (j : ℕ) := ∀ x, (g (adjacency j x)).length ≤ K*(j+3)

def score (j seed : ℕ) :=
  let x := graph K j seed
  if parity x then rank (g (adjacency j x)) + 1 else 0

def chooseOdd (j : ℕ) := graph K j (best (score g K j) (count K j))

lemma maximal {j seed : ℕ} (lt : seed < count K j) (odd : parity (graph K j seed) = true) :
    parity (chooseOdd g K j) = true ∧
    rank (g (adjacency j (graph K j seed))) ≤ rank (g (adjacency j (chooseOdd g K j))) := by
  have h := best_score (score g K j) lt
  dsimp only [score] at h
  rw [ite_eq_left odd] at h
  change _ ≤ (if parity (chooseOdd g K j) then rank (g (adjacency j (chooseOdd g K j)))+1 else 0) at h
  split at h
  · exact ⟨by assumption,Nat.le_of_succ_le_succ h⟩
  · omega

variable {X : Type} {m j seed : X → ℕ} {Γ : X → Store}

lemma printed_score (hb : U m Γ (fun z => (dyadic (j z)).b))
    (hn : U m Γ (fun z => (dyadic (j z)).n)) (hd : U m Γ (fun z => LogRows.order K (j z)))
    (pay : Bound m (fun z => count K (j z))) (hs : U m Γ seed)
    (printer : Prints g) (width : ∀ z, Short g K (j z)) :
    U m Γ (fun z => score g K (j z) (seed z)) := by
  have odd := (candidate_store hb hd hs pay).parityBit hb
  have bits := compose printer (adjacency_word (j:=j) hb hn hd hs pay)
  have num := rank_word bits (pay.mono (by
    intro z
    rw [count]
    apply Nat.pow_le_pow_right (by decide)
    refine (width z (graph K (j z) (seed z))).trans ?_
    unfold LogRows.order reads
    omega))
  exact odd.number (num.op (U.const 1) .add) (U.const 0)

/-- Seed enumeration and maximizing comparison use evaluated words on both
    sides; neither an incumbent score nor its oddness is an external input. -/
lemma selected_matrix (hb : U m Γ (fun z => (dyadic (j z)).b))
    (hn : U m Γ (fun z => (dyadic (j z)).n)) (hd : U m Γ (fun z => LogRows.order K (j z)))
    (total : U m Γ (fun z => count K (j z))) (printer : Prints g) (width : ∀ z, Short g K (j z)) :
    C m Γ (fun z => adjacency (j z) (chooseOdd g K (j z))) := by
  have win := best_word total (fun z => score g K (j z)) (by
    intro Y e Δ r i lift idx
    exact printed_score g K (j:=fun y => j (r y)) (lift.word hb) (lift.word hn) (lift.word hd)
      (lift.word total).bound idx printer (fun y => width (r y)))
  exact adjacency_word (j:=j) hb hn hd win total.bound

end Multi.Hard.Numeric
