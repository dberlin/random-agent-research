module
public import DistNP

@[expose] public section
namespace Adjacent.IdentitySampler
open Machine

private def op (x t f : ℕ) := Nat.pair x (Nat.pair t f)
private def pack : List ℕ → ℕ
  | [] => 0
  | i :: l => Nat.pair i (pack l)

/-- Read one random bit per unary mark, then reverse the temporary stack.
The end test on the second pass distinguishes a false bit from exhaustion. -/
private def program := pack [op 9 2 5, op 5 3 4, op 14 1 0, op 13 1 0,
    op 16 0 6, op 15 7 8, op 2 5 0, op 1 5 0]

private def state (pc i : ℕ) (a b c : List Bool) : State := ⟨pc,i,![a,b,c,[]]⟩

private theorem put (a b c : List Bool) (v : List Bool) :
    Function.update (![a,b,c,[]] : Fin 4 → List Bool) 0 v = ![v,b,c,[]] ∧
    Function.update (![a,b,c,[]] : Fin 4 → List Bool) 1 v = ![a,v,c,[]] ∧
    Function.update (![a,b,c,[]] : Fin 4 → List Bool) 2 v = ![a,b,v,[]] := by
  refine ⟨?_,?_,?_⟩ <;> funext i <;> fin_cases i <;> rfl

private theorem entry_zero (x : ℕ) (l : List ℕ) : entry (pack (x :: l)) 0 = x := by
  simp [entry,pack]

private theorem entry_next (x : ℕ) (l : List ℕ) (k : ℕ) :
    entry (pack (x :: l)) (k+1) = entry (pack l) k := by
  simp [entry,pack,Function.iterate_succ_apply]

private theorem decode (x a b : ℕ) : (op x a b).unpair = (x,Nat.pair a b) := Nat.unpair_pair ..

private theorem read_bit (t : ℕ → Bool) (i : ℕ) (b c : List Bool) :
    (step program t)^[3] (state 1 i [] (true :: b) c) = state 1 (i+1) [] b (t i :: c) := by
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply]
  cases h : t i <;>
    simp [step,state,program,entry_next,entry_zero,decode,h,(put ..).2.1,(put ..).2.2]

private theorem copy_bit (t : ℕ → Bool) (i : ℕ) (a c : List Bool) (v : Bool) :
    (step program t)^[3] (state 5 i a [] (v :: c)) = state 5 i (v :: a) [] c := by
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply]
  cases v <;> simp [step,state,program,entry_next,entry_zero,decode,(put ..).1,(put ..).2.2]

private theorem copy (t : ℕ → Bool) (i : ℕ) (a c : List Bool) :
    (step program t)^[3*c.length+1] (state 5 i a [] c) = state 0 i (c.reverse ++ a) [] [] := by
  induction c generalizing a with
  | nil => simp [step,state,program,entry_next,entry_zero,decode]
  | cons v c ih =>
    rw [List.length_cons,show 3*(c.length+1)+1 = 3*c.length+1+3 by omega,
      Function.iterate_add_apply,copy_bit,ih]
    simp

private theorem scan (t : ℕ → Bool) (n i : ℕ) (c : List Bool) :
    (step program t)^[3*n+1] (state 1 i [] (List.replicate n true) c) =
      state 5 (i+n) [] [] ((List.ofFn (fun j : Fin n => t (i+j.val))).reverse ++ c) := by
  induction n generalizing i c with
  | zero => simp [step,state,program,entry_zero,decode,(put ..).2.1]
  | succ n ih =>
    rw [show 3*(n+1)+1 = 3*n+1+3 by omega,Function.iterate_add_apply,List.replicate_succ,
      read_bit,ih,List.ofFn_succ]
    simp [Nat.add_comm,Nat.add_left_comm]

theorem identity_generated : Generated id id (fun _ x => x) := by
  refine ⟨program,3,fun n t => ?_⟩
  apply stable (t := (3*n+1)+(3*n+1)) _ (by unfold clock; nlinarith [Nat.zero_le (n^3)])
  have init : start n [] = state 1 0 [] (List.replicate n true) [] := by
    unfold start state
    congr 1
    funext i; fin_cases i <;> rfl
  have hc := copy t n [] (List.ofFn (front n t)).reverse
  simp only [List.length_reverse,List.length_ofFn,List.reverse_reverse,List.append_nil] at hc
  unfold output execute
  rw [init,Function.iterate_add_apply,scan]
  simp only [zero_add,List.append_nil]
  rw [show (fun j : Fin n => t j.val) = front n t from rfl,hc]
  rfl

def uniform : DistNP.Sampler :=
  ⟨id,fun _ x => x,⟨1,fun n => by simp [clock]⟩,generated_length identity_generated,identity_generated⟩

#print axioms identity_generated
#print axioms uniform
end Adjacent.IdentitySampler
