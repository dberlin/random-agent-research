module

public import DenseHCSearch

@[expose] public section

namespace DenseHC
open Sum

variable {S B : Type}

/-- An assignment together with its exact image of activated slots. -/
def Assigned (back : S → B → Prop) (act : S → Prop) (r : B → S) : Prop :=
  Function.Injective r ∧ (∀ b, back (r b) b) ∧ ∀ s, act s ↔ ∃ b, r b = s

def Rigid (back : S → B → Prop) (act : S → Prop) : Prop :=
  ∀ r s, Assigned back act r → Assigned back act s → r = s

namespace Packing
variable {I U : Type} (p : Packing I B U)

theorem assigned_right {i : I} {z : B → Bool} {r : U × Bool → Side U}
    (hr : Assigned p.ret (p.select i z) r) {v : U × Bool} (hn : ¬∃ k, p.R i z k = v) :
    r v = inr v := by
  obtain ⟨u,hu⟩ := (hr.2.2 (inr v)).mp hn
  have he := hr.2.1 u
  rw [hu] at he
  change v = u at he
  subst u
  exact hu

theorem assigned_active {i : I} {z : B → Bool} {r : U × Bool → Side U}
    (hr : Assigned p.ret (p.select i z) r) (k : B) : r (p.R i z k) = inl (p.A i k) := by
  have hv := (hr.2.2 (r (p.R i z k))).mpr ⟨_,rfl⟩
  have he := hr.2.1 (p.R i z k)
  cases eq : r (p.R i z k) with
  | inl u =>
    rw [eq] at hv he
    obtain ⟨h,rfl⟩ := hv
    have e := (p.cross i h k).mp he
    rw [e]
  | inr v =>
    rw [eq] at hv he
    change v = p.R i z k at he
    exact False.elim (hv ⟨k,he.symm⟩)

theorem rigid (i : I) (z : B → Bool) : Rigid p.ret (p.select i z) := by
  intro r s hr hs
  funext v
  by_cases h : ∃ k, p.R i z k = v
  · obtain ⟨k,rfl⟩ := h
    exact (p.assigned_active hr k).trans (p.assigned_active hs k).symm
  · exact (p.assigned_right hr h).trans (p.assigned_right hs h).symm

end Packing

variable [Fintype S] [Fintype B] {next : S → S} {go back : S → B → Prop}
    {f : S ⊕ B → S ⊕ B} {act : S → Prop}

theorem outgoing_assignment (hf : Tour (slots next go back) f)
    (sub : ∀ i b, go i b → back i b) (ha : ∀ s, Uses f s ↔ act s) :
    ∃ r, Assigned back act r ∧ ∀ b, f (inl (r b)) = inr b := by
  have ex (b : B) : ∃ i, f (inl i) = inr b := by
    obtain ⟨i|j,h⟩ := hf.2.surj (inr b)
    · exact ⟨i,h⟩
    · have h' := hf.1 (inr j)
      rw [h] at h'
      exact False.elim h'
  let r := fun b => Classical.choose (ex b)
  have h : ∀ b, f (inl (r b)) = inr b := fun b => Classical.choose_spec (ex b)
  refine ⟨r,⟨?_,?_,?_⟩,h⟩
  · intro i j he
    have hi := h i
    rw [he,h j] at hi
    exact (inr.inj hi).symm
  · intro b
    have hb := hf.1 (inl (r b))
    rw [h] at hb
    exact sub _ _ hb
  · intro s
    rw [←ha]
    constructor
    · rintro ⟨b,hb⟩
      exact ⟨b,inl.inj (hf.2.inj ((h b).trans hb.symm))⟩
    · rintro ⟨b,rfl⟩
      exact ⟨b,h b⟩

theorem return_assignment (hn : OneCycle next) (hf : Tour (slots next go back) f)
    (ha : ∀ s, Uses f s ↔ act s) :
    ∃ r, Assigned back act r ∧ ∀ b, f (inr b) = inl (next (r b)) := by
  have ex (b : B) : ∃ i, back i b ∧ f (inr b) = inl (next i) := by
    have h := hf.1 (inr b)
    cases eq : f (inr b) with
    | inr d => rw [eq] at h; exact False.elim h
    | inl s =>
      rw [eq] at h
      obtain ⟨i,hi,e⟩ := h
      exact ⟨i,hi,congrArg inl e⟩
  let r := fun b => Classical.choose (ex b)
  have h : ∀ b, back (r b) b ∧ f (inr b) = inl (next (r b)) := fun b => Classical.choose_spec (ex b)
  refine ⟨r,⟨?_,fun b => (h b).1,?_⟩,fun b => (h b).2⟩
  · intro i j he
    apply @inr.inj S B
    apply hf.2.inj
    rw [(h i).2,(h j).2,he]
  · intro s
    rw [←ha]
    constructor
    · rintro ⟨d,hd⟩
      obtain ⟨i|b,he⟩ := hf.2.surj (inl (next s))
      · have h' := hf.1 (inl i)
        rw [he] at h'
        have eq : s = i := hn.inj h'
        subst i
        rw [hd] at he
        contradiction
      · exact ⟨b,hn.inj (inl.inj ((h b).2.symm.trans he))⟩
    · rintro ⟨b,rfl⟩
      have h' := hf.1 (inl (r b))
      unfold Uses
      cases eq : f (inl (r b)) with
      | inr d => exact ⟨d,rfl⟩
      | inl s =>
        rw [eq] at h'
        change s = next (r b) at h'
        rw [h'] at eq
        have bad := hf.2.inj (eq.trans (h b).2.symm)
        contradiction

theorem rigid_tour (hn : OneCycle next) (sub : ∀ i b, go i b → back i b)
    (rig : Rigid back act) (hf : Tour (slots next go back) f) (ha : ∀ s, Uses f s ↔ act s) :
    ∃ r, Assigned back act r ∧ f = thread next r := by
  obtain ⟨r,hr,he⟩ := outgoing_assignment hf sub ha
  obtain ⟨s,hs,hs'⟩ := return_assignment hn hf ha
  have eq := rig s r hs hr
  subst s
  refine ⟨r,hr,?_⟩
  funext v
  rcases v with i|b
  · by_cases h : ∃ b, r b = i
    · obtain ⟨b,rfl⟩ := h
      exact (he b).trans (thread_taken next hr.1 b).symm
    · rw [thread_free next h]
      have h' := hf.1 (inl i)
      cases e : f (inl i) with
      | inl j => rw [e] at h'; exact congrArg inl h'
      | inr j => exact False.elim (h ((hr.2.2 i).mp ((ha i).mp ⟨j,e⟩)))
  · exact hs' b

end DenseHC
