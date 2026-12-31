module

public import ForcedBits
public import ForcedTokens

@[expose] public section
namespace Multi.Hard.Path
open Multi.TM Multi.BudgetPins Multi.QueryTail

/-- Two b-bit vectors, followed by the current row's reverse answer prefix. -/
def store {b : ℕ} (s : State b) :=
  (List.range b).map (fixed s.1) ++ ((List.range b).map (value s.1) ++ s.2)

theorem store_len {b : ℕ} (s : State b) : (store s).length = b+(b+s.2.length) := by simp [store]

variable {X : Type} {m n : X → ℕ} {Γ : X → Store} {s : ∀ z, State (n z)} {i : X → ℕ}

def Stored (m : X → ℕ) (Γ : X → Store) {n : X → ℕ} (s : ∀ z, State (n z)) :=
  C m Γ (fun z => store (s z))

theorem Stored.bits (h : Stored m Γ s) : C m Γ (fun z => store (s z)) := h

theorem Stored.lift {Y : Type} {d : Y → ℕ} {Δ : Y → Store} {r : Y → X}
    (h : Stored m Γ s) (up : Lift m Γ d Δ r) :
    Stored d Δ (n := fun y => n (r y)) (fun y => s (r y)) := up h.bits

theorem Stored.mark (h : Stored m Γ s) (hn : U m Γ n) (idx : U m Γ i) :
    Bit m Γ (fun z => fixed (s z).1 (i z)) := by
  have first : Bit m Γ (fun z => (store (s z))[i z]?.getD false) := h.bits.bit idx
  refine ((Bit.lt idx hn).pick first (.const false)).congr ?_
  intro z
  by_cases hi : i z < n z
  · rw [decide_eq_true hi,ite_eq_left rfl,store,List.getElem?_append_left (by simpa using hi)]
    simp [hi]
  · simp [hi,fixed]

theorem Stored.symbol (h : Stored m Γ s) (hn : U m Γ n) (idx : U m Γ i) :
    Bit m Γ (fun z => value (s z).1 (i z)) := by
  have second : Bit m Γ (fun z => (store (s z))[n z+i z]?.getD false) := h.bits.bit (hn.op idx .add)
  refine ((Bit.lt idx hn).pick second (.const false)).congr ?_
  intro z
  by_cases hi : i z < n z
  · rw [decide_eq_true hi,ite_eq_left rfl,store,List.getElem?_append_right (by simp),
      List.length_map,List.length_range,Nat.add_sub_cancel_left,List.getElem?_append_left (by simpa using hi)]
    simp [hi]
  · simp [hi,value]

theorem Stored.history (h : Stored m Γ s) (hn : U m Γ n) : C m Γ (fun z => (s z).2) := by
  refine ((h.bits.drop hn).drop hn).congr ?_
  intro z
  have skip (f : ℕ → Bool) (ys : List Bool) : (((List.range (n z)).map f) ++ ys).drop (n z) = ys := by
    rw [List.drop_append_of_le_length (by simp),List.drop_eq_nil_of_le (by simp),List.nil_append]
  rw [store,skip,skip]

theorem writeStore (hn : U m Γ n) (s : ∀ z, State (n z)) (past : C m Γ (fun z => (s z).2))
    (each : ∀ {Y : Type} {d : Y → ℕ} {Δ : Y → Store} (r : Y → X) (i : Y → ℕ),
      (∀ y, i y < n (r y)) → Lift m Γ d Δ r → U d Δ i →
      Bit d Δ (fun y => fixed (s (r y)).1 (i y)) ∧ Bit d Δ (fun y => value (s (r y)).1 (i y))) :
    Stored m Γ s := by
  have tail := prefixBits hn past (fun z => value (s z).1)
    (fun r i hi lift idx => (each r i hi lift idx).2)
  exact prefixBits hn tail (fun z => fixed (s z).1) (fun r i hi lift idx => (each r i hi lift idx).1)

theorem Stored.reset (h : Stored m Γ s) (hn : U m Γ n) :
    Stored m Γ (n := n) (fun z => ((s z).1,[])) := by
  refine writeStore hn _ C.nil ?_
  intro Y d Δ r i _ lift idx
  exact ⟨(h.lift lift).mark (lift.word hn) idx,(h.lift lift).symbol (lift.word hn) idx⟩

theorem emptyStore (hn : U m Γ n) : Stored m Γ (n := n) (fun z => (blank (n z),[])) := by
  refine writeStore hn _ C.nil ?_
  intro Y d Δ r i _ lift idx
  constructor
  · exact (Bit.const false).congr fun z => by simp [fixed,blank]
  · exact (Bit.const false).congr fun z => by simp [value,blank]

end Multi.Hard.Path
