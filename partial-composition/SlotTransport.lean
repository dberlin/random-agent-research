module
public import SlotModel
public import RailStep

@[expose] public section
namespace PartialComposition.Secret.Linear.Slot
open scoped Classical
noncomputable section

/-- On a true block there is exactly one choice of slot and complete word. -/
private theorem gate_word {S G A : Type} {x : Cube (S × G × A)}
    (h : gate S G A x = some true) :
    ∃ (s : S) (w : G → A), (∀ j, x (s,j,w j) = true) ∧
      ∀ (s' : S) (w' : G → A), (∀ j, x (s',j,w' j) = true) → s' = s ∧ w' = w := by
  obtain ⟨s,w,one,other⟩ := gate_true.mp h
  have bit (j : G) (a : A) : x (s,j,a) = true ↔ a = w j := by
    change atSlot x s (j,a) = true ↔ _
    rw [one]
    simp [single]
  refine ⟨s,w,fun j => (bit j _).mpr rfl,?_⟩
  intro s' w' onWord
  have eq : s' = s := by
    by_contra ne
    obtain ⟨j,off⟩ := other s' ne
    exact Bool.false_ne_true ((off (w' j)).symm.trans (onWord j))
  subst s'
  exact ⟨rfl,funext fun j => (bit j _).mp (onWord j)⟩

/-- Each old variable gets a disjoint pool of slots. Within a slot, the
    pattern is fixed and the within-half indices encode the whole word. -/
theorem step_slots {N t : ℕ} {l : List ℕ} {I S A : Type}
    [Fintype I] [Fintype S] [Fintype A] {v : Valid N} {f : Promise (Cube I)}
    (r : Rails v l f) (room : inputs N l < 2^labels N)
    (cap : Fintype.card I * Fintype.card S ≤ weight (bits N) l)
    (letters : Fintype.card A ≤ alphabet t / 2) :
    ∃ r' : Rails v (t :: l) (fun x : Cube (I × S × Group N × A) =>
        composition f (fun _ : I => gate S (Group N) A) (fun i j => x (i,j))), ∀ i,
      ∃ (s : Fin (weight (bits N) l)) (j : Group N) (z : Letter t),
        s.val < Fintype.card I * Fintype.card S ∧
        r'.wire i = (flatten N t (weight (bits N) l) ((s,()),j,z)).val := by
  have space : Fintype.card (I × S) ≤ weight (bits N) l := by rwa [Fintype.card_prod]
  let slot : I × S ↪ Fin (weight (bits N) l) :=
    (Fintype.equivFin (I × S)).toEmbedding.trans (Fin.castLEEmb space)
  let index : A ↪ Fin (Fintype.card (Letter t) / 2) :=
    (Fintype.equivFin A).toEmbedding.trans (Fin.castLEEmb (by
      rwa [show Fintype.card (Letter t) = alphabet t from Fintype.card_fin _]))
  let digit (w : Group N → A) : Digit N t := (0, fun j => index (w j))
  let letter (i : I) (j : Group N) (a : A) := symbol v t (r.wire i) (digit fun _ => a) j
  let pack := flatten N t (weight (bits N) l)
  let wire (z : I × S × Group N × A) :=
    (pack ((slot (z.1,z.2.1),()),z.2.2.1,letter z.1 z.2.2.1 z.2.2.2)).val
  refine ⟨⟨wire, ?_, fun z => (pack ((slot (z.1,z.2.1),()),z.2.2.1,
    letter z.1 z.2.2.1 z.2.2.2)).isLt, ?_⟩, ?_⟩
  · rintro ⟨i,s,j,a⟩ ⟨k,u,m,b⟩ e
    have eq : ((slot (i,s),()),j,letter i j a) = ((slot (k,u),()),m,letter k m b) :=
      pack.injective (Fin.ext e)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (slot.injective (congrArg (fun z => z.1.1) eq))
    have jm : j = m := congrArg (fun z => z.2.1) eq
    subst m
    have ab : a = b := index.injective
      (congrArg Prod.snd ((halves t).symm.injective (congrArg (fun z => z.2.2) eq)))
    subst b
    rfl
  · intro x b hx
    let X (i : I) : Cube (S × Group N × A) := fun j => x (i,j)
    obtain ⟨y,ok,hy⟩ : ∃ y : Cube I, (∀ i, gate S (Group N) A (X i) = some (y i)) ∧
        f y = some b := by
      change composition f (fun _ : I => gate S (Group N) A) X = some b at hx
      unfold composition at hx
      split at hx
      · rename_i h
        exact ⟨h.choose,h.choose_spec,hx⟩
      · contradiction
    obtain ⟨c,hit,col,uniq⟩ := r.legal y b hy
    choose i key active using hit
    choose s w lit onlyWord using fun p => gate_word ((ok (i p)).trans (congrArg some (active p)))
    refine ⟨(c, fun p => (slot (i p,s p), digit (w p))), ?_, col, ?_⟩
    · rintro ⟨p,j⟩
      refine ⟨(i p,s p,j,w p j), ?_, lit p j⟩
      change (pack ((slot (i p,s p),()),j,symbol v t (keyAt v l c p) (digit (w p)) j)).val = _
      rw [key p]
      rfl
    rintro ⟨d,u⟩ hd
    have read (p : Place N l) : ∃ (k : I) (q : S) (a : Group N → A),
        keyAt v l d p = r.wire k ∧ y k = true ∧ (∀ j, X k (q,j,a j) = true) ∧
        u p = (slot (k,q),digit a) := by
      have parts (j : Group N) : ∃ (k : I) (q : S) (a : A), (u p).1 = slot (k,q) ∧
          symbol v t (keyAt v l d p) (u p).2 j = letter k j a ∧ X k (q,j,a) = true := by
        obtain ⟨⟨k,q,m,a⟩,e,onBit⟩ := hd (p,j)
        have eq : (((u p).1,()),j,symbol v t (keyAt v l d p) (u p).2 j) =
            ((slot (k,q),()),m,letter k m a) := pack.injective (Fin.ext e)
        have jm : j = m := congrArg (fun z => z.2.1) eq
        subst m
        exact ⟨k,q,a,congrArg (fun z => z.1.1) eq,congrArg (fun z => z.2.2) eq,onBit⟩
      obtain ⟨k,q,_,sk,_,_⟩ := parts ⟨0, by unfold groups; positivity⟩
      have row (j : Group N) : ∃ a, symbol v t (keyAt v l d p) (u p).2 j = letter k j a ∧
          X k (q,j,a) = true := by
        obtain ⟨k',q',a,sk',h⟩ := parts j
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (slot.injective (sk'.symm.trans sk))
        exact ⟨a,h⟩
      choose a sym onWord using row
      obtain ⟨addr,dig⟩ := recover_digit v ((key_lt v l d p).trans room)
        ((r.bound k).trans room) (d := (u p).2) (d' := digit a) sym
      refine ⟨k,q,a,addr,?_,onWord,Prod.ext sk dig⟩
      cases e : y k with
      | true => rfl
      | false =>
        obtain ⟨j,off⟩ := gate_false.mp ((ok k).trans (congrArg some e)) q
        exact (off (a j)).symm.trans (onWord j)
    have dc := uniq d fun p => by
      obtain ⟨k,_,_,e,h,_,_⟩ := read p
      exact ⟨k,e,h⟩
    subst d
    refine Prod.ext rfl (funext fun p => ?_)
    obtain ⟨k,q,a,e,_,onWord,h⟩ := read p
    have ki := r.inj (e.symm.trans (key p))
    subst k
    obtain ⟨rfl,rfl⟩ := onlyWord p q a onWord
    exact h
  · rintro ⟨i,s,j,a⟩
    refine ⟨slot (i,s),j,letter i j a,?_,rfl⟩
    rw [← Fintype.card_prod]
    exact (Fintype.equivFin (I × S) (i,s)).isLt

#check step_slots
#print axioms step_slots
end
end PartialComposition.Secret.Linear.Slot
