module

public import DenseHCEncode
public import Mathlib.Data.Fintype.Option

@[expose] public section

namespace DenseHC
open Sum
namespace Encoded
variable {X J K : Type}

abbrev Three := Option Bool

def three {α : Type} (x y z : α) : Three → α
  | none => x
  | some false => y
  | some true => z

def only (a b c : Bool) : Prop := ∃! i : Three, three a b c i = true

theorem only_iff (a b c : Bool) : only a b c ↔
    (a ∧ ¬b ∧ ¬c) ∨ (¬a ∧ b ∧ ¬c) ∨ (¬a ∧ ¬b ∧ c) := by
  constructor
  · rintro ⟨(_|(_|_)),h,hu⟩
    · exact Or.inl ⟨h,fun hb => by have := hu (some false) hb; contradiction,
        fun hc => by have := hu (some true) hc; contradiction⟩
    · exact Or.inr (Or.inl ⟨fun ha => by have := hu none ha; contradiction,h,
        fun hc => by have e := hu (some true) hc; simp at e⟩)
    · exact Or.inr (Or.inr ⟨fun ha => by have := hu none ha; contradiction,
        fun hb => by have e := hu (some false) hb; simp at e,h⟩)
  · rintro (⟨ha,hb,hc⟩|⟨ha,hb,hc⟩|⟨ha,hb,hc⟩)
    · refine ⟨none,ha,?_⟩
      rintro (_|(_|_)) h
      · rfl
      · exact False.elim (hb h)
      · exact False.elim (hc h)
    · refine ⟨some false,hb,?_⟩
      rintro (_|(_|_)) h
      · exact False.elim (ha h)
      · rfl
      · exact False.elim (hc h)
    · refine ⟨some true,hc,?_⟩
      rintro (_|(_|_)) h
      · exact False.elim (ha h)
      · exact False.elim (hb h)
      · rfl

def value (x : X → Bool) (l : X × Bool) : Bool := x l.1 == l.2

theorem value_iff (x : X → Bool) (l : X × Bool) : value x l = true ↔ Lit x l := by
  simp [value,Lit]

def neg (l : X × Bool) := (l.1,!l.2)

theorem val_neg (x : X → Bool) (l : X × Bool) : value x (neg l) = !value x l := by
  unfold value neg
  cases l.2 <;> cases x l.1 <;> rfl

theorem triples [Fintype J] (a b c : J → X × Bool) :
    Encoded (fun x => ∀ j, only (value x (a j)) (value x (b j)) (value x (c j)))
      (Fintype.card (J × Three) + Fintype.card J) := by
  let pin := fun p : J × Three => three (a p.1) (b p.1) (c p.1) p.2
  apply (raw (fun p : J × Three => p.1) pin).congr
  intro x
  have he (j : J) (k : Three) : Lit x (pin (j,k)) ↔
      three (value x (a j)) (value x (b j)) (value x (c j)) k = true := by
    rcases k with _|(_|_) <;> exact (value_iff _ _).symm
  constructor
  · intro h j
    obtain ⟨⟨i,k⟩,⟨hi,hk⟩,hu⟩ := h j
    change i = j at hi
    subst i
    exact ⟨k,(he j k).mp hk,fun l hl => congrArg Prod.snd (hu (j,l) ⟨rfl,(he j l).mpr hl⟩)⟩
  · intro h j
    obtain ⟨k,hk,hu⟩ := h j
    refine ⟨(j,k),⟨rfl,(he j k).mpr hk⟩,?_⟩
    rintro ⟨i,l⟩ ⟨hi,hl⟩
    change i = j at hi
    subst i
    exact Prod.ext rfl (hu l ((he j l).mp hl))

theorem and_sound (a b c u v r : Bool) (h : only (!a) c u)
    (g : only (!b) c v) (p : only u v r) : c = (a && b) := by
  rw [only_iff] at h g p
  cases a <;> cases b <;> cases c <;> simp_all

theorem and_complete (a b : Bool) :
    only (!a) (a && b) (a && !b) ∧ only (!b) (a && b) (!a && b) ∧
      only (a && !b) (!a && b) (a == b) := by
  cases a <;> cases b <;> simp [only_iff]

theorem gates [Fintype J] (a b c : J → X × Bool) :
    Encoded (fun x => ∀ j, value x (c j) = (value x (a j) && value x (b j)))
      (15 * Fintype.card J) := by
  let pub := fun l : X × Bool => ((inl l.1 : X ⊕ J × Three),l.2)
  let aux := fun k j => ((inr (j,k) : X ⊕ J × Three),true)
  have t := ((triples (fun j => pub (neg (a j))) (fun j => pub (c j)) (aux none)).combine
    (triples (fun j => pub (neg (b j))) (fun j => pub (c j)) (aux (some false)))).combine
      (triples (aux none) (aux (some false)) (aux (some true)))
  have eq : 15 * Fintype.card J = Fintype.card (J × Three) +
      ((Fintype.card (J × Three) + Fintype.card J + (Fintype.card (J × Three) + Fintype.card J)) +
      (Fintype.card (J × Three) + Fintype.card J)) := by
    simp [Three,Fintype.card_prod]
    omega
  rw [eq]
  apply t.hide.congr
  intro x
  have pv (u : J × Three → Bool) (l : X × Bool) : value (Sum.elim x u) (pub l) = value x l := rfl
  have av (u : J × Three → Bool) (k : Three) (j : J) : value (Sum.elim x u) (aux k j) = u (j,k) := by
    simp [value,aux]
  simp only [pv,av,val_neg]
  constructor
  · rintro ⟨u,⟨h,g⟩,p⟩ j
    exact and_sound _ _ _ _ _ _ (h j) (g j) (p j)
  · intro h
    let u := fun z : J × Three =>
      let l := value x (a z.1)
      let r := value x (b z.1)
      three (l && !r) (!l && r) (l == r) z.2
    refine ⟨u,⟨?_,?_⟩,?_⟩
    · intro j
      rw [h]
      exact (and_complete _ _).1
    · intro j
      rw [h]
      exact (and_complete _ _).2.1
    · intro j
      exact (and_complete _ _).2.2

/-- The mask is true exactly when one source fires, and no two firing
    sources can share an output. Each source is charged just once. -/
def Scatter (dest : J → K) (src : J → Prop) (mask : K → Prop) : Prop :=
  (∀ k, mask k ↔ ∃ j, dest j = k ∧ src j) ∧
  ∀ i j, src i → src j → dest i = dest j → i = j

theorem scatter [Fintype J] [Fintype K] (dest : J → K) (input : J → X × Bool) (out : K → X × Bool) :
    Encoded (fun x => Scatter dest (fun j => Lit x (input j)) (fun k => Lit x (out k)))
      (Fintype.card (K ⊕ J) + Fintype.card K) := by
  let pins := Sum.elim (fun k => neg (out k)) input
  apply (raw (Sum.elim id dest) pins).congr
  intro x
  have left (k : K) : Lit x (pins (inl k)) ↔ ¬ Lit x (out k) := by
    change Lit x (neg (out k)) ↔ _
    rw [←value_iff,val_neg,←value_iff]
    cases value x (out k) <;> simp
  constructor
  · intro h
    constructor
    · intro k
      constructor
      · intro hk
        obtain ⟨j|j,⟨hj,he⟩,_⟩ := h k
        · change j = k at hj
          subst j
          exact False.elim ((left _).mp he hk)
        · exact ⟨j,hj,he⟩
      · rintro ⟨j,hj,he⟩
        by_contra hn
        have bad : (inl k : K ⊕ J) = inr j := (h k).unique ⟨rfl,(left k).mpr hn⟩ ⟨hj,he⟩
        contradiction
    · intro i j hi hj eq
      have e : (inr i : K ⊕ J) = inr j := (h (dest i)).unique ⟨rfl,hi⟩ ⟨eq.symm,hj⟩
      exact inr.inj e
  · rintro ⟨h,inj⟩ k
    by_cases hk : Lit x (out k)
    · obtain ⟨j,hj,he⟩ := (h k).mp hk
      refine ⟨inr j,⟨hj,he⟩,?_⟩
      rintro (i|i) ⟨hi,hi'⟩
      · change i = k at hi
        subst i
        exact False.elim ((left k).mp hi' hk)
      · exact congrArg inr (inj i j hi' he (Eq.trans hi hj.symm))
    · refine ⟨inl k,⟨rfl,(left k).mpr hk⟩,?_⟩
      rintro (i|i) ⟨hi,hi'⟩
      · exact congrArg inl hi
      · exact False.elim (hk ((h k).mpr ⟨i,hi,hi'⟩))

end Encoded
end DenseHC
