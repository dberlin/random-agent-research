module

public import LogDot
public import LogHitting
public import ForcedMatrix

@[expose] public section
namespace Multi.Hard.LogRows
open Multi.TM Multi.Hard.Path Multi.BudgetPins Multi.ParityEdges Finset

variable {X : Type} {m b d seed j : X → ℕ} {Γ : X → Store}

theorem stream_word (hb : U m Γ b) (hd : U m Γ d) (hs : U m Γ seed)
    (pay : Bound m (fun z => 2^(d z+d z))) :
    C m Γ (fun z => stream (d z) (seed z) (b z)) := by
  let src := fun z => unary (b z)
  let v := fun z => stream (d z) (seed z)
  have acc : C (fun y : StepsOf src => m y.1) (frame Γ src v) (fun y => v y.1 y.2.val) := by
    apply C.acc src v
    refine (hb.bound.pull (fun y : StepsOf src => y.1)).mono ?_
    intro y; simpa [v,src] using y.2.isLt.le
  have bit := next_bit (hd.up src v) (hs.up src v) (hb.bits.idx v) acc
    (pay.pull (fun y : StepsOf src => y.1))
  exact (hb.bits.fold v C.nil (appendBits acc (bit.prepend C.nil))).congr fun z => by simp [v]

/-- An all-fixed buffer is a literal graph, not a parity adjustment. This
    reuses the same paid switch reader and adjacency generator as forcing. -/
def filled {n : ℕ} (x : Cube n) : State n := (⟨univ,x⟩,[])

theorem filled_word {n : ℕ} (x : Cube n) : oddCompletion (filled x).1 = x := by
  have f (t : ℕ) (ht : t ≤ n) : freeIndex (filled x).1 t = n := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have mark : fixed (filled x).1 t = true := by simp [fixed,filled,show t < n from ht]
      rw [freeIndex,ite_eq_left mark,ih (by omega)]
  funext i
  rw [oddCompletion,f n le_rfl,ite_eq_right i.isLt.ne,ite_self]
  rfl

theorem candidate_store (hb : U m Γ b) (hd : U m Γ d) (hs : U m Γ seed)
    (pay : Bound m (fun z => 2^(d z+d z))) :
    Stored m Γ (n := b) (fun z => filled (candidate (b z) (d z) (seed z))) := by
  have printed := stream_word hb hd hs pay
  refine writeStore hb _ C.nil ?_
  intro Y e Δ r i hi lift idx
  constructor
  · exact (Bit.const true).congr fun y => by simp [fixed,filled,hi y]
  · have bits : Bit e Δ (fun y => (stream (d (r y)) (seed (r y)) (b (r y)))[i y]?.getD false) :=
      (lift printed).bit idx
    exact bits.congr fun y => by simp [filled,value,candidate,hi y]

theorem adjacency_word (hb : U m Γ (fun z => (dyadic (j z)).b))
    (hn : U m Γ (fun z => (dyadic (j z)).n))
    (hd : U m Γ d) (hs : U m Γ seed) (pay : Bound m (fun z => 2^(d z+d z))) :
    C m Γ (fun z => adjacency (j z) (candidate (dyadic (j z)).b (d z) (seed z))) := by
  have stored := candidate_store hb hd hs pay
  exact (forcedMatrix (j := j) hb hn stored).congr fun z => by rw [filled_word]

end Multi.Hard.LogRows
