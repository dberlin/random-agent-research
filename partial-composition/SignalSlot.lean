module
public import SignalPrice

@[expose] public section
namespace PartialComposition.Secret.Linear.Signal
open LocalRead Finset
variable {N t : ℕ} {l : List ℕ}

def bit (v : Valid N) (l : List ℕ) (c : Choices N l) (p : Place N l) :=
  (keyAt v l c p).testBit (RecoveryBound.target l)

def slot (N : ℕ) : (l : List ℕ) → Choices N l → Place N l → ℕ
  | [], _, _ => 0
  | _ :: _, c, p => (c.2 p.1).1.val

theorem fields (v : Valid N) (l : List ℕ) (c : Choices N l) (p : Place N l) :
    ∃ a, keyAt v l c p = node N l p (bit v l c p) (slot N l c p) a := by
  cases l with
  | nil =>
    refine ⟨0, ?_⟩
    change Bool at c
    change c.toNat = (c.toNat.testBit 0).toNat
    cases c <;> decide
  | cons t l =>
    obtain ⟨p,j⟩ := p
    refine ⟨((c.2 p).2.2 j).val, ?_⟩
    have h : bit v (t::l) c (p,j) = halfBit v j (keyAt v l c.1 p) (c.2 p).2.1.val :=
      RecoveryBound.child v c p j
    rw [h]
    exact (assemble_eq v j (keyAt v l c.1 p) (c.2 p)).symm

/-- One complete address reveals the slot shared by the sibling group. -/
theorem slot_eq (v : Valid N) (a b : Choices N (t::l)) (p : Place N l) (j i : Group N)
    (eq : keyAt v (t::l) a (p,j) = keyAt v (t::l) b (p,j)) :
    slot N (t::l) a (p,i) = slot N (t::l) b (p,i) := by
  have h := (flatten N t (weight (bits N) l)).injective (Fin.ext eq)
  exact congrArg (fun z => z.1.1.val) h

theorem all_children (v : Valid N) (room : inputs N l < 2^labels N)
    (a b : Choices N (t::l)) (p : Place N l)
    (eq : ∀ j, bit v (t::l) a (p,j) = bit v (t::l) b (p,j)) :
    keyAt v l a.1 p = keyAt v l b.1 p := by
  apply decode_all v ((key_lt v l a.1 p).trans room) ((key_lt v l b.1 p).trans room)
    (r:=(a.2 p).2.1.val) (u:=(b.2 p).2.1.val)
  exact fun j => (RecoveryBound.child v a p j).symm.trans ((eq j).trans (RecoveryBound.child v b p j))

theorem selected (v : Valid N) (a b : Choices N (t::l)) (p : Place N l)
    (J : Finset (Group N)) (stop : Stops v l p J)
    (shared : slot N l a.1 p = slot N l b.1 p)
    (eq : ∀ j ∈ J, bit v (t::l) a (p,j) = bit v (t::l) b (p,j)) :
    bit v l a.1 p = bit v l b.1 p := by
  obtain ⟨x,hx⟩ := fields v l a.1 p
  obtain ⟨y,hy⟩ := fields v l b.1 p
  rw [← shared] at hy
  apply same_slot v l p J stop _ _ (slot N l a.1 p) x y (a.2 p).2.1.val (b.2 p).2.1.val
  intro j hj
  rw [← hx, ← hy]
  exact (RecoveryBound.child v a p j).symm.trans ((eq j hj).trans (RecoveryBound.child v b p j))

#check selected
#print axioms selected
#check all_children
#print axioms all_children
#check slot_eq
#print axioms slot_eq
end PartialComposition.Secret.Linear.Signal
