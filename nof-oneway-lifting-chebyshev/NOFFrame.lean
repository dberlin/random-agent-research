module

public import NOFCore

@[expose] public section
noncomputable section
open Classical
namespace NOF

abbrev Words (k : ℕ) := Board k (List Bool)

/-- Untagged broadcasts, with no bound on the number of possible transcripts.
The first k players' strategies are specified extensionally by locality. -/
structure Trace (Y A : Type) (k c : ℕ) where
  run : Y → Board k A → Words k
  budget : ∀ y z, ∑ j, (run y z j).length ≤ c
  framed : ∀ y z y' z' j, Earlier j (run y z) (run y' z') →
    run y z j <+: run y' z' j → run y z j = run y' z' j
  locality : ∀ y x z j, Same j x z → Earlier j (run y x) (run y z) → run y x j = run y z j
  reply : Words k → Board k A → Bool

variable {Y A : Type} {k c : ℕ}
def Trace.out (t : Trace Y A k c) (y : Y) (z : Board k A) := t.reply (t.run y z) z

def flatten (w : Words k) := (List.ofFn w).flatten

theorem flatten_length (w : Words k) : (flatten w).length = ∑ j, (w j).length := by
  induction k with
  | zero => simp [flatten]
  | succ k ih =>
    rw [Fin.sum_univ_succ, ← ih (fun j => w j.succ)]
    simp [flatten,List.ofFn_succ]

theorem append_comparable {a b x y : List Bool} (e : a ++ x = b ++ y) : a <+: b ∨ b <+: a := by
  induction a generalizing b with
  | nil => simp
  | cons a as ih =>
    cases b with
    | nil => simp
    | cons b bs =>
      obtain ⟨rfl,h⟩ := List.cons.inj e
      rcases ih h with ⟨l,hl⟩|⟨l,hl⟩
      · exact .inl ⟨l,by simp [hl]⟩
      · exact .inr ⟨l,by simp [hl]⟩

def Parses (w v : Words k) := ∀ j, Earlier j w v → w j <+: v j → w j = v j

theorem Parses.tail {w v : Words (k+1)} (p : Parses w v) (h : w 0 = v 0) :
    Parses (fun j : Fin k => w j.succ) (fun j => v j.succ) := by
  intro j hj
  apply p
  intro i hi
  cases i using Fin.cases with
  | zero => exact h
  | succ i => exact hj i (Fin.succ_lt_succ_iff.mp hi)

theorem parse_unique {w v : Words k} (h : Parses w v) (h' : Parses v w)
    {a b : List Bool} (e : flatten w ++ a = flatten v ++ b) : w = v := by
  induction k with
  | zero => exact Subsingleton.elim _ _
  | succ k ih =>
    simp only [flatten,List.ofFn_succ,List.flatten_cons,List.append_assoc] at e
    have he : w 0 = v 0 := by
      rcases append_comparable e with he|he
      · exact h 0 (fun i hi => (not_lt_of_ge (Fin.zero_le i) hi).elim) he
      · exact (h' 0 (fun i hi => (not_lt_of_ge (Fin.zero_le i) hi).elim) he).symm
    rw [he] at e
    have ht := ih (h.tail he) (h'.tail he.symm) (List.append_cancel_left e)
    funext i
    cases i using Fin.cases with
    | zero => exact he
    | succ i => exact congrFun ht i

namespace Trace
variable (t : Trace Y A k c)

def padded (y : Y) (z : Board k A) :=
  flatten (t.run y z) ++ List.replicate (c - (flatten (t.run y z)).length) false

theorem length (y : Y) (z : Board k A) : (t.padded y z).length = c := by
  simp only [padded,List.length_append,List.length_replicate,flatten_length]
  exact Nat.add_sub_of_le (t.budget y z)

def tag (y : Y) (z : Board k A) : Fin (2^c) :=
  (wordEquiv c).symm (fun i => (t.padded y z).get (Fin.cast (t.length y z).symm i))

theorem tag_word (y : Y) (z : Board k A) :
    List.ofFn (wordEquiv c (t.tag y z)) = t.padded y z := by
  simp only [tag,Equiv.apply_symm_apply]
  apply List.ext_getElem
  · simp [length]
  · intro i hi hj; simp

theorem unique {y y' : Y} {z z' : Board k A} (e : t.tag y z = t.tag y' z') :
    t.run y z = t.run y' z' := by
  apply parse_unique (t.framed y z y' z') (t.framed y' z' y z)
    (a := List.replicate (c - (flatten (t.run y z)).length) false)
    (b := List.replicate (c - (flatten (t.run y' z')).length) false)
  change t.padded y z = t.padded y' z'
  rw [← tag_word,← tag_word,e]

def decode (m : Fin (2^c)) : Words k :=
  if he : ∃ w, ∃ y z, t.tag y z = m ∧ t.run y z = w then he.choose else fun _ => []

theorem decode_tag (y : Y) (z : Board k A) : t.decode (t.tag y z) = t.run y z := by
  have h : ∃ w, ∃ y' z', t.tag y' z' = t.tag y z ∧ t.run y' z' = w := ⟨_,y,z,rfl,rfl⟩
  rw [decode,dite_eq_left h]
  obtain ⟨y',z',hm,hw⟩ := h.choose_spec
  exact hw.symm.trans (t.unique hm)

def tagged : Broadcast Y A k c where
  run := t.tag
  msg := t.decode
  budget y z := by simp only [decode_tag]; exact t.budget y z
  framed y z y' z' j := by simp only [decode_tag]; exact t.framed y z y' z' j
  locality y x z j := by simp only [decode_tag]; exact t.locality y x z j
  distinct y z y' z' := by
    simp only [decode_tag]
    intro e
    have hp : t.padded y z = t.padded y' z' := by rw [padded,padded,e]
    apply (wordEquiv c).injective
    apply List.ofFn_injective
    rw [tag_word,tag_word,hp]
  reply m := t.reply (t.decode m)

theorem out_tagged (y : Y) (z : Board k A) : t.tagged.out y z = t.out y z := by
  simp [Broadcast.out,tagged,decode_tag,out]
end Trace

namespace Broadcast
variable (p : Broadcast Y A k c)

def lookup (w : Words k) :=
  if h : ∃ m, p.msg m = w ∧ ∃ y z, p.run y z = m then h.choose else 0

theorem lookup_msg (y : Y) (z : Board k A) : p.lookup (p.msg (p.run y z)) = p.run y z := by
  have h : ∃ m, p.msg m = p.msg (p.run y z) ∧ ∃ y' z', p.run y' z' = m := ⟨_,rfl,y,z,rfl⟩
  rw [lookup,dite_eq_left h]
  obtain ⟨he,y',z',hr⟩ := h.choose_spec
  rw [← hr] at he ⊢
  exact p.distinct _ _ _ _ he

def trace : Trace Y A k c where
  run y z := p.msg (p.run y z)
  budget := p.budget
  framed := p.framed
  locality := p.locality
  reply w := p.reply (p.lookup w)

theorem out_trace (y : Y) (z : Board k A) : p.trace.out y z = p.out y z := by
  simp [Trace.out,trace,lookup_msg,out]
end Broadcast

theorem players_iff_trace (F : Task Y (Board k A)) (ε : ℝ) (c : ℕ) :
    Players F ε c ↔ Public (Trace Y A k c) Trace.out F ε := by
  constructor
  · rintro ⟨I,i,d,π,h⟩
    refine ⟨I,i,d,fun j => (π j).trace,?_⟩
    simpa only [Broadcast.out_trace] using h
  · rintro ⟨I,i,d,π,h⟩
    refine ⟨I,i,d,fun j => (π j).tagged,?_⟩
    simpa only [Trace.out_tagged] using h

end NOF
