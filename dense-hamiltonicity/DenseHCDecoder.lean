module

public import DenseHCMasks

@[expose] public section

namespace DenseHC.Masks
open Sum Encoded

abbrev Port (M R : Type) := (M × R) × Bool

variable {M T R B X : Type}

def Matches (p : T → B → R) (x : X → Bool) (f : M → X) (g : T → X)
    (word : B → X) (out : Port M R → X) : Prop :=
  ∃ m t, One x f m ∧ One x g t ∧
    ∀ v, x (out v) = true ↔ ∃ h, ((m,p t h),x (word h)) = v

theorem active_macro (p : T → B → R) (m : M) (t : T) (z : B → Bool) (v : Port M R) :
    (∃ h, ((m,p t h),z h) = v) ↔ v.1.1 = m ∧ active p t z (v.1.2,v.2) := by
  obtain ⟨⟨u,r⟩,d⟩ := v
  constructor
  · rintro ⟨h,he⟩
    simp only [Prod.mk.injEq] at he
    exact ⟨he.1.1.symm,h,Prod.ext he.1.2 he.2⟩
  · rintro ⟨hu,h,he⟩
    change u = m at hu
    subst u
    have hl := congrArg Prod.fst he
    have hr := congrArg Prod.snd he
    exact ⟨h,Prod.ext (Prod.ext rfl hl) hr⟩

variable [Fintype M] [Fintype T] [Fintype R] [Fintype B]

def decodeCost (M T R B : Type) [Fintype M] [Fintype T] [Fintype R] [Fintype B] :=
  Fintype.card (R × Bool) + ((Fintype.card M + Fintype.card Unit + lookupCost T B R) +
    15 * Fintype.card (Port M R))

theorem decode (p : T → B → R) (inj : ∀ t, Function.Injective (p t))
    (f : M → X) (g : T → X) (word : B → X) (out : Port M R → X) :
    Encoded (fun x => Matches p x f g word out) (decodeCost M T R B) := by
  classical
  let pub := fun i : X => (inl i : X ⊕ R × Bool)
  let a := fun v : Port M R => (pub (f v.1.1),true)
  let b := fun v : Port M R => ((inr (v.1.2,v.2) : X ⊕ R × Bool),true)
  let c := fun v => (pub (out v),true)
  have enc := ((one (pub ∘ f)).combine
    (lookup p inj (pub ∘ g) (pub ∘ word) inr)).combine (gates a b c)
  apply enc.hide.congr
  intro x
  have rel (m : M) (t : T) (u : R × Bool → Bool) (hf : One x f m)
      (hu : ∀ v, u v = true ↔ active p t (x ∘ word) v) (v : Port M R) :
      (value (Sum.elim x u) (c v) = (value (Sum.elim x u) (a v) && value (Sum.elim x u) (b v))) ↔
      (x (out v) = true ↔ ∃ h, ((m,p t h),x (word h)) = v) := by
    rw [Bool.eq_iff_iff,active_macro p m t (fun h => x (word h)) v]
    rw [Bool.and_eq_true,value_iff,value_iff,value_iff]
    change (x (out v) = true ↔ x (f v.1.1) = true ∧ u (v.1.2,v.2) = true) ↔ _
    rw [hf v.1.1,hu]
    rfl
  constructor
  · rintro ⟨u,⟨⟨m,hm⟩,⟨t,ht,hu⟩⟩,h⟩
    exact ⟨m,t,hm,ht,fun v => (rel m t u hm hu v).mp (h v)⟩
  · rintro ⟨m,t,hm,ht,h⟩
    let u := fun v => decide (active p t (x ∘ word) v)
    have hu : ∀ v, u v = true ↔ active p t (x ∘ word) v := by simp [u]
    exact ⟨u,⟨⟨m,hm⟩,⟨t,ht,hu⟩⟩,fun v => (rel m t u hm hu v).mpr (h v)⟩

def diffCost (M : Type) [Fintype M] := Fintype.card M +
  (Fintype.card M + Fintype.card Unit + 15 * Fintype.card M + 15 * Fintype.card M)

theorem different (f g : M → X) : Encoded
    (fun x => ∃ i, x (f i) = true ∧ x (g i) = false) (diffCost M) := by
  classical
  let d := fun i => ((inr i : X ⊕ M),true)
  let p := fun i => ((inl (f i) : X ⊕ M),true)
  let q := fun i => ((inl (g i) : X ⊕ M),false)
  have enc := ((one (fun i => (inr i : X ⊕ M))).combine (gates d p d)).combine (gates d q d)
  apply enc.hide.congr
  intro x
  constructor
  · rintro ⟨u,⟨⟨i,hi⟩,hp⟩,hq⟩
    have h : u i = true := (hi i).mpr rfl
    have l := hp i
    have r := hq i
    simp [value,d,p,q,h] at l r
    exact ⟨i,l,r⟩
  · rintro ⟨i,hi,hj⟩
    let u := fun j => decide (j = i)
    refine ⟨u,⟨⟨i,?_⟩,?_⟩,?_⟩
    · intro j
      simp [u]
    · intro j
      by_cases he : j = i
      · subst j
        simp [u,d,p,value,hi]
      · simp [u,d,p,value,he]
    · intro j
      by_cases he : j = i
      · subst j
        simp [u,d,q,value,hj]
      · simp [u,d,q,value,he]

end DenseHC.Masks
