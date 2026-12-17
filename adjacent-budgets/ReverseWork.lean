module
public import ReverseProof
public import MaskWriter

@[expose] public section
namespace Adjacent.Reverse
open Finset Filter Layout Protocol Adjacent.Uniform Machine Adjacent.Runtime
variable {s e : ℕ}

/-- For a materialized query the labels, including all leading zeros, can
be written in a single traversal. The argument, unary tolerance and tape
remain resident throughout this one clocked call. -/
def chargeCall (e : ℕ) (x : Word (length s)) :=
  64*((List.ofFn x).length+1)+clock e (length s+tolerance s)+tolerance s+1

def calls (e s : ℕ) := 2*s*(64*(length s+1)+bits e s+tolerance s+1)

def chargeLevel (A : Heuristic e) (tag : Fin 2) (q : Query s) (z : Draw e s) (i : Levels s) :=
  let build := ∑ j : Fin (2*s), chargeCall e (query s tag q z.1 i j)
  let check := verifyWork tag q (propose A tag q z i)
  build + (check+2*s+1) + 1

theorem level_bound (A : Heuristic e) (tag : Fin 2) (q : Query s) (z : Draw e s) (i : Levels s)
    (hs : 0 < s) : chargeLevel A tag q z i ≤ calls e s+(verifyCap s+2*s+1)+1 := by
  unfold chargeLevel
  apply Nat.add_le_add_right
  apply Nat.add_le_add
  · apply sum_cap
    intro j
    simp only [chargeCall,List.length_ofFn,bits,le_refl]
  exact Nat.add_le_add_right (Nat.add_le_add_right (verify_bound hs tag q _) _) _

/-- Full search over trials, full inner search again on a successful trial,
and materialization of a final candidate. Both passes may short circuit but
neither requires evaluating any acceptance predicate on an unclocked input. -/
def charge (A : Heuristic e) : MaskWriter.Charge (coins e) := fun s tag q u =>
  let all := ∑ a : Fin (tries s*8), ∑ i : Levels s, chargeLevel A tag q (draws e s u a) i
  coins e s + 2*all + calls e s + (verifyCap s+2*s+1)

theorem charge_bound (A : Heuristic e) (s : ℕ) (tag : Fin 2) (q : Query s) (r : Word (coins e s)) :
    charge A s tag q r ≤ workCap e s := by
  let per := (height (2*s)+1+1)*(calls e s+(verifyCap s+2*s+1)+1)
  unfold charge workCap
  dsimp only
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Nat.add_le_add_left
  rw [Nat.mul_assoc 2]
  apply Nat.mul_le_mul_left
  apply le_trans _ (Nat.mul_le_mul_right per (Nat.le_succ (tries s*8)))
  apply sum_cap
  intro a
  have hs : 0 < s := by
    by_contra! h
    have := a.isLt
    simp [tries,Nat.eq_zero_of_le_zero h] at this
  exact (sum_cap fun i => level_bound A tag q (draws e s r a) i hs).trans
    (Nat.mul_le_mul_right _ (Nat.le_succ _))

#print axioms charge_bound
end Adjacent.Reverse
