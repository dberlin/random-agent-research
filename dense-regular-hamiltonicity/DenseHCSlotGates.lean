module

public import DenseHCPackGates

@[expose] public section

namespace DenseHC.Factor.Circuit
open Profile Finset
open scoped Classical

variable {X V I B : Type} {S T : Env X} {n L : ℕ} {G : X → DGraph V} {p : X → Labels V I}

def Labeled (S : Env X) (p : X → Labels V I) :=
  (∀ i, Tagged S (fun x => (p x).row i)) ∧ (∀ i, Tagged S (fun x => (p x).col i))

theorem Labeled.save (h : Labeled S p) (e : Spent S T n) : Labeled T p :=
  ⟨fun i => (h.1 i).save e,fun i => (h.2 i).save e⟩

theorem pattern_wire (a : Matrix S G) (l : Labeled S p) (t : Pattern I) (e : V × V) :
    ∃ T, Spent S T 4 ∧ Wire T (fun x => G x e.1 e.2 ∧ pattern (p x) e.1 e.2 = t) := by
  obtain ⟨T,k,u⟩ := conj (l.1 e.1 t.1.1) (l.2 e.1 t.1.2)
  obtain ⟨U,j,v⟩ := conj ((l.1 e.2 t.2.1).save k) ((l.2 e.2 t.2.2).save k)
  obtain ⟨P,w,q⟩ := conj (u.save j) v
  obtain ⟨W,b,h⟩ := conj ((a e.1 e.2).save ((k.thenPay j).thenPay w)) q
  refine ⟨W,((k.thenPay j).thenPay w).thenPay b,h.eq ?_⟩
  intro x
  rcases t with ⟨⟨_,_⟩,⟨_,_⟩⟩
  simp only [pattern,Prod.mk.injEq]

variable [Fintype V]

def Named (S : Env X) (Z : X → B → V → Prop) := ∀ t i, Wire S (fun x => Z x t i)

omit [Fintype V] in
theorem Named.save {Z : X → B → V → Prop} (h : Named S Z) (e : Spent S T n) :
    Named T Z := fun t i => (h t i).save e

theorem pack_pattern (ready : Ready S) (a : Matrix S G) (l : Labeled S p)
    (hn : 1 ≤ Fintype.card V) (t : Pattern I) (r : ℕ) :
    ∃ T, Spent S T ((4 + packingCost r) * Fintype.card V ^ 2) ∧
      ∃ s : X → Fin r → Option (V × V), (∀ i, Tagged T (fun x => s x i)) ∧
        ∀ x, Packing (fun e => G x e.1 e.2 ∧ pattern (p x) e.1 e.2 = t) (s x) := by
  let E := fun x (e : V × V) => G x e.1 e.2 ∧ pattern (p x) e.1 e.2 = t
  obtain ⟨T,k,bit⟩ := wires (S := S) (fun e x => E x e) 4
    (fun g e => pattern_wire (a.save g) (l.save g) t e)
  obtain ⟨U,s,u,h,valid⟩ := pack_gates (ready.save k) E bit hn r
  rw [Fintype.card_prod] at k
  exact ⟨U,k.join u (le_of_eq (by ring)),s,h,valid⟩

variable [Fintype I]

def slotCost (I : Type) [Fintype I] (L : ℕ) :=
  Fintype.card (Pattern I) * (4 + packingCost (2*L+1)) + Fintype.card (Slots I L)

theorem slots (ready : Ready S) (a : Matrix S G) (l : Labeled S p)
    (hn : 1 ≤ Fintype.card V) (L : ℕ) :
    ∃ T Z, Spent S T (slotCost I L * Fintype.card V ^ 2) ∧ Named (B := Slots I L) T Z ∧
      ∀ x, Packed (G x) (p x) (Z x) L := by
  let r := 2 * L + 1
  let Good := fun (T : Env X) (t : Pattern I) => ∃ s : X → Fin r → Option (V × V),
    (∀ i, Tagged T (fun x => s x i)) ∧
    ∀ x, Packing (fun e => G x e.1 e.2 ∧ pattern (p x) e.1 e.2 = t) (s x)
  have keep : ∀ {T U : Env X} {k t}, Spent T U k → Good T t → Good U t := by
    rintro _ _ _ _ e ⟨s,h,v⟩; exact ⟨s,fun i => (h i).save e,v⟩
  obtain ⟨T,k,h⟩ := parallel (S := S) (P := Good) ((4 + packingCost r) * Fintype.card V ^ 2) keep
    (fun e t => pack_pattern (ready.save e) (a.save e) (l.save e) hn t r)
  unfold Good at h
  choose s tag valid using h
  let Z := fun x => name (L := L) (fun t => s t x)
  obtain ⟨U,u,hz⟩ := wires (S := T) (fun z : Slots I L × V => fun x => Z x z.1 z.2)
    (Fintype.card V) (fun e z => ends_of_pick ((ready.save k).save e)
      ((tag z.1.1 z.1.2.1).save e) z.2 z.1.2.2)
  rw [Fintype.card_prod] at u
  exact ⟨U,Z,k.join u (le_of_eq (by unfold slotCost r; ring)),fun t i => hz (t,i),
    fun x => packed_of_matching _ (fun t => valid t x)⟩

end DenseHC.Factor.Circuit
