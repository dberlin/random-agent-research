module

public import DenseHCGates

@[expose] public section

namespace DenseHC
open Sum Encoded

namespace Masks
variable {X T R B M : Type}

def One (x : X → Bool) (f : T → X) (t : T) : Prop := ∀ u, x (f u) = true ↔ u = t

theorem one [Fintype T] (f : T → X) :
    Encoded (fun x => ∃ t, One x f t) (Fintype.card T + Fintype.card Unit) := by
  apply (Encoded.raw (fun _ : T => ()) (fun t => (f t,true))).congr
  intro x
  constructor
  · intro h
    obtain ⟨t,ht,hu⟩ := h ()
    exact ⟨t,fun i => ⟨fun hi => hu i ⟨rfl,hi⟩,fun he => he.symm ▸ ht.2⟩⟩
  · rintro ⟨t,h⟩ ⟨⟩
    exact ⟨t,⟨rfl,(h t).mpr rfl⟩,fun i hi => (h i).mp hi.2⟩

def dest (p : T → B → R) (s : T × B × Bool) := (p s.1 s.2.1,s.2.2)

def active (p : T → B → R) (t : T) (z : B → Bool) (v : R × Bool) :=
  ∃ h, (p t h,z h) = v

theorem scatter_iff (p : T → B → R) (inj : ∀ t, Function.Injective (p t))
    (t : T) (z : B → Bool) (mask : R × Bool → Prop) :
    Scatter (dest p) (fun j => j.1 = t ∧ z j.2.1 = j.2.2) mask ↔
        (∀ v, mask v ↔ active p t z v) := by
  have test (v : R × Bool) : (∃ j, dest p j = v ∧ j.1 = t ∧ z j.2.1 = j.2.2) ↔ active p t z v := by
    constructor
    · rintro ⟨⟨u,h,e⟩,he,ht,hz⟩
      change u = t at ht
      change z h = e at hz
      subst u e
      exact ⟨h,he⟩
    · rintro ⟨h,hv⟩
      exact ⟨(t,h,z h),hv,rfl,rfl⟩
  constructor
  · exact fun h v => (h.1 v).trans (test v)
  · intro h
    refine ⟨fun v => (h v).trans (test v).symm,?_⟩
    rintro ⟨i,k,e⟩ ⟨j,l,d⟩ ⟨hi,_⟩ ⟨hj,_⟩ he
    change i = t at hi
    change j = t at hj
    subst i j
    have eq : k = l := inj t (congrArg Prod.fst he)
    subst k
    have hd := congrArg Prod.snd he
    exact Prod.ext rfl (Prod.ext rfl hd)

variable [Fintype T] [Fintype B] [Fintype R]

def lookupCost (T B R : Type) [Fintype T] [Fintype B] [Fintype R] :=
  Fintype.card (T × B × Bool) + (Fintype.card T + Fintype.card Unit +
    15 * Fintype.card (T × B × Bool) +
    (Fintype.card ((R × Bool) ⊕ T × B × Bool) + Fintype.card (R × Bool)))

theorem lookup (p : T → B → R) (inj : ∀ t, Function.Injective (p t))
    (f : T → X) (word : B → X) (mask : R × Bool → X) :
    Encoded (fun x => ∃ t, One x f t ∧ ∀ v, x (mask v) = true ↔ active p t (x ∘ word) v)
      (lookupCost T B R) := by
  let L := X ⊕ T × B × Bool
  let tag := fun t => (inl (f t) : L)
  let a := fun j : T × B × Bool => (tag j.1,true)
  let b := fun j : T × B × Bool => ((inl (word j.2.1) : L),j.2.2)
  let c := fun j : T × B × Bool => ((inr j : L),true)
  let out := fun v => ((inl (mask v) : L),true)
  have enc := ((one tag).combine (gates a b c)).combine (scatter (dest p) c out)
  apply enc.hide.congr
  intro x
  let gate := fun j : T × B × Bool => x (f j.1) && (x (word j.2.1) == j.2.2)
  have rel (u : T × B × Bool → Bool) :
      (∀ j, value (Sum.elim x u) (c j) = (value (Sum.elim x u) (a j) && value (Sum.elim x u) (b j))) ↔
      u = gate := by
    simp [value,a,b,c,tag,gate,funext_iff]
  have aux (t : T) (ht : One x f t) : (fun j => Lit (Sum.elim x gate) (c j)) =
      (fun j => j.1 = t ∧ (x ∘ word) j.2.1 = j.2.2) := by
    funext j
    simp [Lit,c,gate,ht j.1]
  constructor
  · rintro ⟨u,⟨⟨t,ht⟩,hu⟩,hs⟩
    have eq := (rel u).mp hu
    subst u
    change One x f t at ht
    rw [aux t ht] at hs
    exact ⟨t,ht,(scatter_iff p inj t (x ∘ word) _).mp hs⟩
  · rintro ⟨t,ht,hs⟩
    refine ⟨gate,⟨⟨t,ht⟩,(rel _).mpr rfl⟩,?_⟩
    rw [aux t ht]
    exact (scatter_iff p inj t (x ∘ word) _).mpr hs

end Masks
end DenseHC
