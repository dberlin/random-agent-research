module

public import ErasureTransport

@[expose] public section
namespace LeakyCovers.ErasureTransport
open BinaryRadix VisitStorage ErasureAddress RowRouter

variable {W w : ℕ} {tape : List Bool} {vs : List (List Bool)}

/-- The address uses a scratch register, but the payload goes directly onto
`dst`. Each `receive` step reads one bit and writes one bit. -/
def drainFlat (W w : ℕ) : ℕ → List Bool → List Bool → List Bool → ℕ →
    Option (List Bool) × ℕ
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
          let v := receive w rest dst (a.2+e.cost)
          match v.1 with
          | none => (none,v.2)
          | some (out,tail) => drainFlat W w n t.1 tail out v.2

private theorem receiveOnto (xs src dst : List Bool) (c : ℕ) :
    receive xs.length (xs ++ src) dst c = (some (xs.reverse ++ dst,src),c + 2*xs.length) := by
  induction xs generalizing dst c with
  | nil => simp [receive]
  | cons b bs ih =>
    simp only [List.length_cons, List.cons_append, receive, ih, List.reverse_cons,
      List.append_assoc, List.nil_append, Nat.mul_succ]
    rw [Nat.add_right_comm, Nat.add_assoc]

private theorem flatField {n : ℕ} {xs : List Bool} (len : xs.length = n)
    (src dst : List Bool) (c : ℕ) :
    receive n (xs.reverse ++ src) dst c = (some (xs ++ dst,src),c + 2*n) := by
  simpa only [List.length_reverse, len, List.reverse_reverse] using
    receiveOnto xs.reverse src dst c

/-- The suffix is arbitrary, even truncated: rejection costs only the
cursor decrement, address transfer and comparison, independent of `w`. -/
theorem drainFlat_mismatch {k : ℕ} (fit : k+1 < 2^W) {addr : List Bool}
    (len : addr.length = W) (bad : addr ≠ word W k) (w fuel : ℕ)
    (rest dst : List Bool) (c : ℕ) :
    drainFlat W w (fuel+1) (word W (k+1)) (addr.reverse ++ rest) dst c =
      (none,c + 7*W) := by
  simp only [drainFlat, down_succ fit, Bool.false_eq_true, ite_false, flatField len,
    List.append_nil, mismatch_spec addr (word W k) (len.trans (word_length W k).symm),
    decide_eq_true bad, ite_true, len]
  congr 1
  ring

private theorem flatUnderflow (W : ℕ) :
    down (word W 0) true = (List.replicate W true,true,3*W) := by
  induction W <;> simp_all [word, down, List.replicate_succ, Nat.mul_succ]

/-- Reversal and flattening occur only in the specification. The final
borrow is charged even on an empty tape. Neither width needs to be positive. -/
theorem drainFlat_spec (p : Packed W w tape vs) {fuel : ℕ} (room : vs.length < fuel)
    (dst : List Bool) (c : ℕ) :
    drainFlat W w fuel (word W vs.length) tape dst c =
      (some (vs.reverse.flatten ++ dst), c + vs.length * (7*W + 2*w) + 3*W) := by
  induction p generalizing dst c fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ n => simp [drainFlat, flatUnderflow]
  | @push src old xs _ len fit ih =>
    cases fuel with
    | zero => omega
    | succ n =>
      have bound : old.length < n := by simpa using room
      simp only [List.length_cons, drainFlat, down_succ fit, Bool.false_eq_true, ite_false,
        flatField (word_length W old.length), List.append_nil,
        mismatch_spec (word W old.length) _ rfl, ne_eq, not_true_eq_false, decide_false,
        word_length, flatField len, ih bound, List.reverse_cons, List.flatten_append,
        List.flatten_cons, List.flatten_nil, List.append_assoc]
      congr 1
      ring

/-- A trace of actual `sendFrame` calls. Address and payload bits are
supplied at the sender; producing them is outside the transfer charge. -/
inductive Sent (W w : ℕ) (start : ℕ) : List Bool × ℕ → List (List Bool) → Prop where
  | nil : Sent W w start ([],start) []
  | push {src old xs c} : Sent W w start (src,c) old → xs.length = w →
      old.length+1 < 2^W →
      Sent W w start (sendFrame (word W old.length) xs src c) (xs :: old)

theorem Sent.spec {start : ℕ} {s : List Bool × ℕ} (h : Sent W w start s vs) :
    Packed W w s.1 vs ∧ s.2 = start + vs.length * (2*(W+w)) := by
  induction h with
  | nil => exact ⟨.nil, by simp⟩
  | push _ len fit ih =>
    rw [sendFrame_spec]
    refine ⟨.push ih.1 len fit, ?_⟩
    simp only at ih
    simp only [word_length, len, List.length_cons, ih.2]
    ring

theorem Sent.drainFlat_spec {start : ℕ} {s : List Bool × ℕ} (h : Sent W w start s vs)
    {fuel : ℕ} (room : vs.length < fuel) (dst : List Bool) :
    drainFlat W w fuel (word W vs.length) s.1 dst s.2 =
      (some (vs.reverse.flatten ++ dst), start + vs.length * (9*W + 4*w) + 3*W) := by
  rw [ErasureTransport.drainFlat_spec h.spec.1 room, h.spec.2]
  congr 1
  ring

#check drainFlat_mismatch
#print axioms drainFlat_mismatch
#check drainFlat_spec
#print axioms drainFlat_spec
#check Sent.spec
#print axioms Sent.spec
#check Sent.drainFlat_spec
#print axioms Sent.drainFlat_spec

end LeakyCovers.ErasureTransport
