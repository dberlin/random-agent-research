module

public import ErasureActivationCost

@[expose] public section
namespace LeakyCovers.ErasureTransport
open BinaryRadix VisitStorage ErasureAddress RowRouter

/-! `walkLive` conses a closure over the current DFS path. Instead put the
path itself on a flat bit stack, followed by its destination (the old kept
lane). On the return trip the destination must match the descending output
cursor before any payload is installed. Thus the stack reverses both the
record order and the bits within each field; neither reversal is a free
operation on a list of views. A bit moved between stores costs one source
read and one destination write. Fixed wiring and constants are free. -/

variable {W w : ℕ} {tape : List Bool} {vs : List (List Bool)}

def sendField : List Bool → List Bool → ℕ → List Bool × ℕ
  | [], dst, c => (dst,c)
  | b :: bs, dst, c => sendField bs (b :: dst) (c+2)

def sendFrame (addr data tape : List Bool) (c : ℕ) : List Bool × ℕ :=
  let t := sendField data tape c
  sendField addr t.1 t.2

private theorem send_spec (xs dst : List Bool) (c : ℕ) :
    sendField xs dst c = (xs.reverse ++ dst,c + 2*xs.length) := by
  induction xs generalizing dst c with
  | nil => simp [sendField]
  | cons b bs ih =>
    simp only [sendField, ih, List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons, Nat.mul_succ]
    rw [Nat.add_right_comm, Nat.add_assoc]

theorem sendFrame_spec (addr data tape : List Bool) (c : ℕ) :
    sendFrame addr data tape c =
      (addr.reverse ++ (data.reverse ++ tape), c + 2*(addr.length+data.length)) := by
  simp only [sendFrame, send_spec, Nat.mul_add]
  rw [Nat.add_right_comm, Nat.add_assoc]

/-- Consume exactly one field, returning the unread suffix, not a fresh
slice of the rest of the stack. Truncation is a failed transfer. -/
def receive : ℕ → List Bool → List Bool → ℕ → Option (List Bool × List Bool) × ℕ
  | 0, src, dst, c => (some (dst,src),c)
  | _+1, [], _, c => (none,c)
  | n+1, b :: bs, dst, c => receive n bs (b :: dst) (c+2)

private theorem receive_spec (xs src dst : List Bool) (c : ℕ) :
    receive xs.length (xs ++ src) dst c = (some (xs.reverse ++ dst,src),c + 2*xs.length) := by
  induction xs generalizing dst c with
  | nil => simp [receive]
  | cons b bs ih =>
    simp only [List.length_cons, List.cons_append, receive, ih, List.reverse_cons,
      List.append_assoc, List.nil_append, Nat.mul_succ]
    rw [Nat.add_right_comm, Nat.add_assoc]

private theorem field {n : ℕ} {xs : List Bool} (len : xs.length = n) (src : List Bool) (c : ℕ) :
    receive n (xs.reverse ++ src) [] c = (some (xs,src),c + 2*n) := by
  simpa only [List.length_reverse, len, List.reverse_reverse, List.append_nil] using
    receive_spec xs.reverse src [] c

/-- XOR then OR reduction. Mismatched widths also inhibit the write. -/
def mismatch : List Bool → List Bool → Wire
  | [], [] => ⟨false,0⟩
  | x :: xs, y :: ys => join (diff x y) (mismatch xs ys)
  | _, _ => ⟨true,0⟩

theorem mismatch_spec (xs ys : List Bool) (len : xs.length = ys.length) :
    mismatch xs ys = ⟨decide (xs ≠ ys),2*xs.length⟩ := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [mismatch]
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at len
      cases x <;> cases y <;> simp [mismatch, join, diff, ih ys len, Nat.mul_succ] <;> omega

/-- `fuel` is a structural cap. Only the borrow of the kept cursor, not a
supplied natural-number length, ends the stream successfully. No conversion
of a tag to a natural number or random access is used. -/
def drain (W w : ℕ) : ℕ → List Bool → List Bool → List (List Bool) → ℕ →
    Option (List (List Bool)) × ℕ
  | 0, _, _, _, c => (none,c)
  | n+1, idx, src, dst, c =>
    let t := down idx true
    let c₁ := c + t.2.2
    if t.2.1 then (if src.isEmpty then some dst else none,c₁) else
      let a := receive W src [] c₁
      match a.1 with
      | none => (none,a.2)
      | some (addr,rest) =>
        let e := mismatch addr t.1
        if e.bit then (none,a.2+e.cost) else
          let v := receive w rest [] (a.2+e.cost)
          match v.1 with
          | none => (none,v.2)
          | some (data,tail) => drain W w n t.1 tail (data :: dst) v.2

/-- The newest entry has the next consecutive destination. `vs` is a
specification in reverse visitation order, not an argument to the machine. -/
inductive Packed (W w : ℕ) : List Bool → List (List Bool) → Prop where
  | nil : Packed W w [] []
  | push {src old xs} : Packed W w src old → xs.length = w → old.length+1 < 2^W →
      Packed W w ((word W old.length).reverse ++ (xs.reverse ++ src)) (xs :: old)

private theorem underflow (W : ℕ) :
    down (word W 0) true = (List.replicate W true,true,3*W) := by
  induction W <;> simp_all [word, down, List.replicate_succ, Nat.mul_succ]

def returnCost (W w : ℕ) := 3*W + 2*W + 2*W + 2*w

theorem drain_spec (p : Packed W w tape vs) {fuel : ℕ} (room : vs.length < fuel)
    (dst : List (List Bool)) (c : ℕ) :
    drain W w fuel (word W vs.length) tape dst c =
      (some (vs.reverse ++ dst), c + returnCost W w * vs.length + 3*W) := by
  induction p generalizing dst c fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ n => simp [drain, underflow]
  | @push src old xs _ len fit ih =>
    cases fuel with
    | zero => omega
    | succ n =>
      have bound : old.length < n := by simpa using room
      simp only [List.length_cons, drain, down_succ fit, Bool.false_eq_true, ite_false,
        field (word_length W old.length), mismatch_spec (word W old.length) _ rfl,
        ne_eq, not_true_eq_false, decide_false, word_length, field len, ih bound,
        List.reverse_cons, List.append_assoc, List.singleton_append, Nat.mul_succ]
      congr 1
      unfold returnCost
      ring

/-- A corrupted address cannot silently install a payload at the wrong slot. -/
example : drain 2 1 2 (word 2 1) (sendFrame (word 2 1) [true] [] 0).1 [] 0 =
    (none,14) := by decide

#check sendFrame_spec
#print axioms sendFrame_spec
#check mismatch_spec
#print axioms mismatch_spec
#check drain_spec
#print axioms drain_spec

end LeakyCovers.ErasureTransport
