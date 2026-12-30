module

public import DenseHCSlots

@[expose] public section

namespace DenseHC
open Sum

variable {S B T D : Type}

def beside (g : S → B → Prop) (h : T → D → Prop) : S ⊕ T → B ⊕ D → Prop
  | inl s, inl b => g s b
  | inr t, inr d => h t d
  | _, _ => False

theorem routing_beside (g : S → B → Prop) (h : T → D → Prop)
    (a : S → Prop) (b : T → Prop) :
    Routing (beside g h) (Sum.elim a b) ↔ Routing g a ∧ Routing h b := by
  constructor
  · rintro ⟨r, inj, hr, ha⟩
    have left : ∀ i, ∃ s, r (inl i) = inl s := by
      intro i
      have hi := hr (inl i)
      cases he : r (inl i) with
      | inl s => exact ⟨s, rfl⟩
      | inr t => rw [he] at hi; exact False.elim hi
    have right : ∀ j, ∃ t, r (inr j) = inr t := by
      intro j
      have hj := hr (inr j)
      cases he : r (inr j) with
      | inr t => exact ⟨t, rfl⟩
      | inl s => rw [he] at hj; exact False.elim hj
    let l := fun i => Classical.choose (left i)
    let q := fun j => Classical.choose (right j)
    have hl : ∀ i, r (inl i) = inl (l i) := fun i => Classical.choose_spec (left i)
    have hq : ∀ j, r (inr j) = inr (q j) := fun j => Classical.choose_spec (right j)
    refine ⟨⟨l, ?_, ?_, ?_⟩, ⟨q, ?_, ?_, ?_⟩⟩
    · intro i j he
      exact inl.inj (inj (by rw [hl,hl,he]))
    · intro i
      have hi := hr (inl i)
      rw [hl] at hi
      exact hi
    · intro s
      simpa [Sum.exists,hl,hq] using ha (inl s)
    · intro i j he
      exact inr.inj (inj (by rw [hq,hq,he]))
    · intro j
      have hj := hr (inr j)
      rw [hq] at hj
      exact hj
    · intro t
      simpa [Sum.exists,hl,hq] using ha (inr t)
  · rintro ⟨⟨l,il,hl,al⟩,⟨q,iq,hq,aq⟩⟩
    refine ⟨Sum.map l q, ?_, ?_, ?_⟩
    · rintro (i|i) (j|j) he <;> simp at he ⊢
      · exact il he
      · exact iq he
    · rintro (i|j)
      · exact hl i
      · exact hq j
    · rintro (s|t)
      · simpa [Sum.exists] using al s
      · simpa [Sum.exists] using aq t

/-- A position has one owner. A shared satellite enforces one choice per owner. -/
theorem exactlyOne (owner : S → B) (act : S → Prop) :
    Routing (fun s b => owner s = b) act ↔ ∀ b, ∃! s, owner s = b ∧ act s := by
  constructor
  · rintro ⟨r,_,hr,ha⟩ b
    refine ⟨r b, ⟨hr b,(ha _).mpr ⟨b,rfl⟩⟩, ?_⟩
    rintro s ⟨he,hs⟩
    obtain ⟨c,rfl⟩ := (ha s).mp hs
    rw [hr] at he
    rw [he]
  · intro h
    let r := fun b => Classical.choose (h b).exists
    have hr : ∀ b, owner (r b) = b ∧ act (r b) := fun b => Classical.choose_spec (h b).exists
    refine ⟨r, ?_, fun b => (hr b).1, ?_⟩
    · intro i j he
      exact (hr i).1.symm.trans ((congrArg owner he).trans (hr j).1)
    · intro s
      constructor
      · intro hs
        exact ⟨owner s, (h _).unique (hr _) ⟨rfl,hs⟩⟩
      · rintro ⟨b,rfl⟩
        exact (hr b).2

/-- The tuple indicators for a gate have a unique satisfying extension. -/
def TupleCode {J : Type} (ok : (J → Bool) → Prop) (x : J → Bool)
    (pick : {y // ok y} → Prop) : Prop :=
  (∃! y, pick y) ∧ ∀ j, (x j = true ↔ ∃ y, pick y ∧ y.val j = true)

theorem tupleCode_iff {J : Type} (ok : (J → Bool) → Prop) (x : J → Bool) :
    (∃! pick, TupleCode ok x pick) ↔ ok x := by
  have value : ∀ pick, TupleCode ok x pick → ∀ y, pick y → y.val = x := by
    intro pick hp y hy
    funext j
    apply Bool.eq_iff_iff.mpr
    rw [hp.2 j]
    constructor
    · exact fun h => ⟨y,hy,h⟩
    · rintro ⟨t,ht,he⟩
      rw [hp.1.unique hy ht]
      exact he
  constructor
  · rintro ⟨pick,hp,_⟩
    obtain ⟨y,hy,_⟩ := hp.1
    exact (value pick hp y hy) ▸ y.property
  · intro hx
    let z : {y // ok y} := ⟨x,hx⟩
    refine ⟨fun y => y = z, ⟨⟨z,rfl,fun _ h => h⟩, ?_⟩, ?_⟩
    · intro j
      simp [z]
    · intro pick hp
      funext y
      apply propext
      constructor
      · exact fun hy => Subtype.ext (value pick hp y hy)
      · rintro rfl
        obtain ⟨u,hu,_⟩ := hp.1
        have he : u = z := Subtype.ext (value pick hp u hu)
        exact he ▸ hu

end DenseHC
