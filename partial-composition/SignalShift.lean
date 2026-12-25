module
public import SignalModel

@[expose] public section
namespace PartialComposition.Secret.Linear.Signal
open LocalRead Finset
variable {N : ℕ}

theorem node_bit (l : List ℕ) (p : Place N l) (b : Bool) (s a : ℕ) :
    (node N l p b s a).testBit (RecoveryBound.target l) = b := by
  cases l with
  | nil =>
    simp only [node, RecoveryBound.target]
    cases b <;> decide
  | cons t l =>
    simp only [node, RecoveryBound.target, finish_bit, lt_self_iff_false, ite_false, ite_true]

/-- In each pair of labels, both the common group and the common slot cancel. -/
private theorem node_xor (l : List ℕ) (p q : Place N l) (b c : Bool) (s t a d : ℕ) :
    node N l p b s a ^^^ node N l p c s d = node N l q b t a ^^^ node N l q c t d := by
  cases l with
  | nil => rfl
  | cons u l =>
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_xor, node, finish_bit]
    split
    · rfl
    split
    · rfl
    simp only [Bool.xor_self]

private theorem shift (v : Valid N) (l : List ℕ) (p q : Place N l) (J : Finset (Group N))
    (stop : Stops v l p J) (b c : Bool) (s a a' r r' : ℕ)
    (eq : ∀ j ∈ J, halfBit v j (node N l q b s a) r = halfBit v j (node N l q c s a') r') :
    b = c := by
  refine stop b c (fun j => halfBit v j (node N l p b 0 a) r)
    (fun j => halfBit v j (node N l p c 0 a') r') ⟨a,r,fun _ => rfl⟩ ⟨a',r',fun _ => rfl⟩ ?_
  intro j hj
  apply (show ∀ x y : Bool, (x ^^ y) = false → x = y by decide)
  rw [← half_add, node_xor l p q b c 0 s, half_add, eq j hj, Bool.xor_self]

theorem same_slot (v : Valid N) (l : List ℕ) (p : Place N l) (J : Finset (Group N))
    (h : Stops v l p J) (b c : Bool) (s a a' r r' : ℕ)
    (eq : ∀ j ∈ J, halfBit v j (node N l p b s a) r = halfBit v j (node N l p c s a') r') :
    b = c :=
  shift v l p p J h b c s a a' r r' eq

theorem stops_iff (v : Valid N) (l : List ℕ) (p q : Place N l) (J : Finset (Group N)) :
    Stops v l p J ↔ Stops v l q J := by
  have move (x y : Place N l) (h : Stops v l x J) : Stops v l y J := by
    rintro b c f g ⟨a,r,hf⟩ ⟨a',r',hg⟩ agree
    apply shift v l x y J h b c 0 a a' r r'
    intro j hj
    rw [← hf j, ← hg j, agree j hj]
  exact ⟨move p q, move q p⟩

#check node_bit
#print axioms node_bit
#check same_slot
#print axioms same_slot
#check stops_iff
#print axioms stops_iff
end PartialComposition.Secret.Linear.Signal
