module
public import TapeConsumer

@[expose] public section
namespace ThresholdCounting.TapeConsumer
open AnsweringTape Finset

variable {n C v p q : ℕ} (P : Printer n C v q) (c : Caps v p) (d : ℕ)

/-- The accepted width product defaults to one on every rejected slot.
The empty auxiliary string is always available, even when C or n is zero. -/
theorem width_pos : 1 ≤ maxB P c d := by
  let i : Index n C := (fun _ => false, ⟨0,fun _ => false⟩)
  have pos : 0 < (AnsweringTape.slot P c d i).width := Finset.prod_pos fun _ _ => by omega
  exact Nat.succ_le_of_lt (pos.trans_le (le_sup (f:=fun j => (AnsweringTape.slot P c d j).width) (mem_univ i)))

/-- Used only in the proof: the algorithm does not compute the maximum
before deciding which records to keep. -/
def clipped : Caps v p := ⟨c.L,maxB P c d,c.base,width_pos P c d⟩

theorem check_clipped (i : Index n C) :
    check (clipped P c d) d (P.run i) = check c d (P.run i) := by
  have iff (a : AnsweringTape.Record v d) :
      check (clipped P c d) d (P.run i) = some a ↔ check c d (P.run i) = some a := by
    constructor
    · intro h
      obtain ⟨r,eq,scope,t,len,w⟩ := (checked_iff _ _ _ _).mp h
      exact (checked_iff _ _ _ _).mpr ⟨r,eq,scope,t,len,w.trans (max_caps P c d).2⟩
    · intro h
      have aeq : AnsweringTape.slot P c d i = a := by simp only [AnsweringTape.slot,h,Option.getD_some]
      have w : a.width ≤ maxB P c d := by
        rw [← aeq]
        exact le_sup (f:=fun j => (AnsweringTape.slot P c d j).width) (mem_univ i)
      obtain ⟨r,eq,scope,t,len,_⟩ := (checked_iff _ _ _ _).mp h
      exact (checked_iff _ _ _ _).mpr ⟨r,eq,scope,t,len,w⟩
  cases h : check c d (P.run i) with
  | some a => exact (iff a).mpr h
  | none =>
    cases ha : check (clipped P c d) d (P.run i) with
    | none => rfl
    | some a => exact ((iff a).mp ha).symm.trans h

variable (V : Verifier n v q) (u : ℕ)

/-- Identical computation including costs, ordering, repetitions and
membership flags. No assumption that even one slot succeeds. -/
theorem run_clipped : run V P (clipped P c d) d u = run V P c d u := by
  have eq : loadOne P (clipped P c d) d u = loadOne P c d u := by
    funext i
    exact congrArg (fun z : Option (AnsweringTape.Record v d) =>
      (⟨z.getD (AnsweringTape.Record.blank v d),
        P.time i + ((AnsweringTape.Record.common v p + ((P.run i).map AnsweringTape.Record.payload).getD 0)^u + 0)⟩ :
        Counted (AnsweringTape.Record v d))) (check_clipped P c d i)
  have loaded : load P (clipped P c d) d u = load P c d u := by unfold load; rw [eq]
  have built : build P (clipped P c d) d u = build P c d u := by unfold build; rw [loaded]
  unfold run
  rw [built]

/-- The answering-tape example of the paper. The dyadic rate uses only
the largest retained width, not the possibly much larger advertised cap. -/
theorem actual_max {R : ℕ} (large : 2 ≤ n) (poly : c.L ≤ n^q)
    (rate : 2^d * logs n (maxB P c d) p ≤ R*n) :
    (run V P c d u).cost ≤ 2^((coefficient C q R u + 3)*n) := by
  have s : Schedule n q d R (clipped P c d) := ⟨large,poly,rate⟩
  rw [← run_clipped P c d V u]
  exact exponential V P _ d u s

end ThresholdCounting.TapeConsumer
