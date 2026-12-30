module

public import DenseHCController
public import Mathlib.Data.Fintype.Option

@[expose] public section

namespace DenseHC
open Sum

namespace Table
variable {S W : Type} (a : W → S → Prop)

abbrev Occ := W ⊕ (S ⊕ {i : S × W // a i.2 i.1})

def controller : Controller S (Occ a) (Option S) (W ⊕ S) where
  owner
    | inl _ => none
    | inr (inl s) => some s
    | inr (inr i) => some i.val.1
  pin
    | inl w => (inl w,true)
    | inr (inl s) => (inr s,false)
    | inr (inr i) => (inl i.val.2,true)
  output s := (inr s,true)

theorem decode {x : W ⊕ S → Bool} (hx : (controller a).accepts x) :
    ∃ w, (fun s => Lit x ((controller a).output s)) = a w := by
  have root := hx none
  obtain ⟨w|(_|_),h,hu⟩ := root
  · have hw : x (inl w) = true := h.2
    refine ⟨w,?_⟩
    funext s
    apply propext
    change (x (inr s) = true) ↔ a w s
    constructor
    · intro hs
      obtain ⟨v|(t|i),he,_⟩ := hx (some s)
      · exact False.elim (by simpa [controller] using he.1)
      · have ht : t = s := Option.some.inj he.1
        subst t
        have hf : x (inr s) = false := he.2
        exact False.elim (by simp [hs] at hf)
      · have ht : i.val.1 = s := Option.some.inj he.1
        have hw' : i.val.2 = w := inl.inj (hu (inl i.val.2) ⟨rfl,he.2⟩)
        rw [← ht,← hw']
        exact i.property
    · intro ha
      by_contra ht
      have hf : x (inr s) = false := Bool.eq_false_iff.mpr ht
      have eq : (inr (inl s) : Occ a) = inr (inr ⟨(s,w),ha⟩) :=
        (hx (some s)).unique ⟨rfl,hf⟩ ⟨rfl,hw⟩
      simp at eq
  · simp [controller] at h
  · simp [controller] at h

noncomputable def encode (w : W) : W ⊕ S → Bool := by
  classical
  exact Sum.elim (fun u => decide (u = w)) (fun s => decide (a w s))

theorem output (w : W) : (fun s => Lit (encode a w) ((controller a).output s)) = a w := by
  funext s
  simp [Lit,controller,encode]

theorem encode_valid (w : W) : (controller a).accepts (encode a w) := by
  classical
  rintro (_|s)
  · refine ⟨inl w,by simp [controller,Lit,encode],?_⟩
    rintro (u|(s|i)) h <;> simp [controller,Lit,encode] at h ⊢
    exact h
  · by_cases hs : a w s
    · refine ⟨inr (inr ⟨(s,w),hs⟩),by simp [controller,Lit,encode],?_⟩
      rintro (u|(t|⟨⟨t,u⟩,htu⟩)) h <;> simp [controller,Lit,encode] at h ⊢
      · obtain ⟨rfl,hn⟩ := h
        exact hn hs
      · exact h
    · refine ⟨inr (inl s),by simp [controller,Lit,encode,hs],?_⟩
      rintro (u|(t|⟨⟨t,u⟩,htu⟩)) h <;> simp [controller,Lit,encode] at h ⊢
      · exact h.1
      · obtain ⟨rfl,rfl⟩ := h
        exact hs htu

theorem realizes (P : (S → Prop) → Prop) :
    (∃ x, (controller a).accepts x ∧ P (fun s => Lit x ((controller a).output s))) ↔
      ∃ w, P (a w) := by
  constructor
  · rintro ⟨x,hx,hp⟩
    obtain ⟨w,he⟩ := decode a hx
    rw [he] at hp
    exact ⟨w,hp⟩
  · rintro ⟨w,hw⟩
    refine ⟨encode a w,encode_valid a w,?_⟩
    rw [output]
    exact hw

end Table
end DenseHC
