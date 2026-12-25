module
public import SlotModel
public import ExactRails

@[expose] public section
namespace PartialComposition.Secret.Linear.Slot
open scoped Classical
noncomputable section

/-- Rebuild the digit using the rank of the given word in its own fiber. -/
private theorem word_digit {N t : ℕ} (v : Valid N)
    (low : Fin (Fintype.card (Letter t) / 2)) (y : Cube (Group N)) :
    ∃ d : Digit N t, ∀ j, symbol v t (reader N y).val d j = (halves t).symm (y j,low) := by
  let s := Fin.ofNat (2^labels N) (reader N y).val
  let e := selectPattern (reader N) s (v.count s) v.le
  obtain ⟨k,hk⟩ := e.surjective ⟨y,(Fin.ofNat_val_eq_self _).symm⟩
  refine ⟨(k,fun _ => low),fun j => ?_⟩
  change (halves t).symm ((e k).val j,low) = _
  rw [hk]

/-- Each old variable gets a separate slot, with one wire in each half of
    each group. A singleton word naming the first unused address cannot
    serve any old occurrence, so it represents a false variable. -/
theorem ghost_step {N t : ℕ} {l : List ℕ} {I : Type} [Fintype I] {v : Valid N}
    {f : Promise (Cube I)} (r : Rails v l f) (large : 16 ≤ depth N)
    (room : inputs N l + 1 < 2^labels N) (cap : Fintype.card I ≤ weight (bits N) l) :
    ∃ (g : Promise (Cube (I × Group N × Bool))) (r' : Rails v (t :: l) g),
      (∀ i, ∃ (s : Fin (weight (bits N) l)) (j : Group N) (a : Letter t),
        s.val < Fintype.card I ∧
        r'.wire i = (flatten N t (weight (bits N) l) ((s,()),j,a)).val) ∧
      ∀ (z : Cube I) (y : Cube (I × Group N)) (c : Bool),
        (∀ i, (reader N (fun j => y (i,j))).val = if z i then r.wire i else inputs N l) →
        f z = some c → g (fun u => decide (y (u.1,u.2.1) = u.2.2)) = some c := by
  let slot : I ↪ Fin (weight (bits N) l) :=
    (Fintype.equivFin I).toEmbedding.trans (Fin.castLEEmb cap)
  let low := ((halves t) ⟨0, by unfold alphabet; positivity⟩).2
  let letter (b : Bool) := (halves t).symm (b,low)
  let pack := flatten N t (weight (bits N) l)
  let wire (u : I × Group N × Bool) := (pack ((slot u.1,()),u.2.1,letter u.2.2)).val
  let g : Promise (Cube (I × Group N × Bool)) := fun x =>
    if h : ∃! d, railHit v (t :: l) wire x d then some (colorAt N (t :: l) h.exists.choose)
    else none
  refine ⟨g,⟨wire,?_,fun u => (pack ((slot u.1,()),u.2.1,letter u.2.2)).isLt,?_⟩,
    fun u => ⟨slot u.1,u.2.1,letter u.2.2,(Fintype.equivFin I u.1).isLt,rfl⟩,?_⟩
  · rintro ⟨i,j,b⟩ ⟨k,m,a⟩ eq
    have parts : ((slot i,()),j,letter b) = ((slot k,()),m,letter a) :=
      pack.injective (Fin.ext eq)
    exact Prod.ext (slot.injective (congrArg (fun u => u.1.1) parts))
      (Prod.ext (congrArg (fun u => u.2.1) parts)
        (congrArg Prod.fst ((halves t).symm.injective (congrArg (fun u => u.2.2) parts))))
  · intro x c hx
    unfold g at hx
    split at hx
    · next h =>
        exact ⟨_,h.exists.choose_spec,Option.some.inj hx,fun _ hd => h.unique hd h.exists.choose_spec⟩
    · contradiction
  intro z y b hy hz
  let x : Cube (I × Group N × Bool) := fun u => decide (y (u.1,u.2.1) = u.2.2)
  let addr (i : I) := (reader N (fun j => y (i,j))).val
  choose digit sym using fun i : I => word_digit (t := t) v low (fun j => y (i,j))
  obtain ⟨c,hit,col,uniq⟩ := r.legal z b hz
  choose a key active using hit
  let term : Choices N (t :: l) := (c,fun p => (slot (a p),digit (a p)))
  have hits : railHit v (t :: l) wire x term := by
    rintro ⟨p,j⟩
    refine ⟨(a p,j,y (a p,j)),?_,by simp [x]⟩
    have e : keyAt v l c p = (reader N (fun j => y (a p,j))).val := by
      rw [key p, hy, ite_eq_left (active p)]
    change (pack ((slot (a p),()),j,symbol v t (keyAt v l c p) (digit (a p)) j)).val = _
    rw [e,sym]
  have alone (w : Choices N (t :: l)) (hw : railHit v (t :: l) wire x w) : w = term := by
    obtain ⟨d,u⟩ := w
    have read (p : Place N l) : ∃ i, keyAt v l d p = r.wire i ∧ z i = true ∧
        u p = (slot i,digit i) := by
      have part (j : Group N) : ∃ i, (u p).1 = slot i ∧
          symbol v t (keyAt v l d p) (u p).2 j = letter (y (i,j)) := by
        obtain ⟨⟨i,k,b'⟩,eq,onBit⟩ := hw (p,j)
        have parts : (((u p).1,()),j,symbol v t (keyAt v l d p) (u p).2 j) =
            ((slot i,()),k,letter b') := pack.injective (Fin.ext eq)
        have jk : j = k := congrArg (fun q => q.2.1) parts
        subst k
        have bit : y (i,j) = b' := of_decide_eq_true onBit
        subst b'
        exact ⟨i,congrArg (fun q => q.1.1) parts,congrArg (fun q => q.2.2) parts⟩
      -- The slot forces the same old variable in every group.
      obtain ⟨i,si,_⟩ := part ⟨0,(by decide : 0 < 128).trans_le (group_bound large).2.1⟩
      have row (j : Group N) : symbol v t (keyAt v l d p) (u p).2 j =
          symbol v t (addr i) (digit i) j := by
        obtain ⟨k,sk,eq⟩ := part j
        rw [slot.injective (sk.symm.trans si)] at eq
        exact eq.trans (sym i j).symm
      have lt := key_lt v l d p
      obtain ⟨e,dig⟩ := recover_digit v (lt.trans ((Nat.lt_succ_self _).trans room))
        (reader N (fun j => y (i,j))).isLt row
      rw [hy] at e
      split at e
      · next on => exact ⟨i,e,on,Prod.ext si dig⟩
      · exact (lt.ne e).elim
    have dc := uniq d fun p => by
      obtain ⟨i,e,onBit,_⟩ := read p
      exact ⟨i,e,onBit⟩
    subst d
    refine Prod.ext rfl (funext fun p => ?_)
    obtain ⟨i,e,_,h⟩ := read p
    rw [r.inj (e.symm.trans (key p))] at h
    exact h
  have h : ∃! d, railHit v (t :: l) wire x d := ⟨term,hits,alone⟩
  change g x = some b
  rw [show g x = some (colorAt N (t :: l) h.exists.choose) from dite_eq_left h,
    alone _ h.exists.choose_spec,show colorAt N (t :: l) term = b from col]

#check ghost_step
#print axioms ghost_step
end
end PartialComposition.Secret.Linear.Slot
