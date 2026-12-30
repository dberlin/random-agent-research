module

public import DenseHCGraph
public import Mathlib.Data.Fintype.Sum

@[expose] public section

namespace DenseHC
open Sum

variable {V : Type}

abbrev Triple (V : Type) := V ⊕ (V ⊕ V)
abbrev tin (i : V) : Triple V := inl i
abbrev mid (i : V) : Triple V := inr (inl i)
abbrev tout (i : V) : Triple V := inr (inr i)

def triple (G : DGraph V) : DGraph (Triple V)
  | inl _, inl _ => False
  | inl i, inr (inl j) => i = j
  | inl i, inr (inr j) => G j i
  | inr (inl i), inl j => i = j
  | inr (inl _), inr (inl _) => False
  | inr (inl i), inr (inr j) => i = j
  | inr (inr i), inl j => G i j
  | inr (inr i), inr (inl j) => i = j
  | inr (inr _), inr (inr _) => False

def owner : Triple V → V := Sum.elim id (Sum.elim id id)

def along (f : V → V) : Triple V → Triple V
  | inl i => mid i
  | inr (inl i) => tout i
  | inr (inr i) => tin (f i)

variable {G : DGraph V} {g : Triple V → Triple V} {f : V → V}

theorem triple_symm (G : DGraph V) : ∀ i j, triple G i j → triple G j i := by
  rintro (i|(i|i)) (j|(j|j)) h <;> first | exact h | exact Eq.symm h

theorem along_iff : Tour (triple G) (along f) ↔ Tour G f := by
  constructor
  · intro h
    refine ⟨fun i => h.1 (tout i),?_⟩
    intro P hs i hi j
    have step : ∀ u, P (owner u) → P (owner (along f u)) := by
      rintro (u|(u|u)) hu
      · exact hu
      · exact hu
      · exact hs u hu
    exact h.2 (P ∘ owner) step (tin i) hi (tin j)
  · intro h
    constructor
    · rintro (i|(i|i))
      · exact Eq.refl _
      · exact Eq.refl _
      · exact h.1 i
    · intro P hs i hi j
      have start : ∃ v, P (tin v) := by
        rcases i with v|(v|v)
        · exact ⟨v,hi⟩
        · exact ⟨f v,hs _ (hs _ hi)⟩
        · exact ⟨f v,hs _ hi⟩
      obtain ⟨v,hv⟩ := start
      have all := h.2 (fun u => P (tin u)) (fun _ hu => hs _ (hs _ (hs _ hu))) v hv
      rcases j with u|(u|u)
      · exact all u
      · exact hs _ (all u)
      · exact hs _ (hs _ (all u))

theorem middle_forced (hg : Tour (triple G) g) (i : V) :
    (g (tin i) = mid i ∧ g (mid i) = tout i) ∨
      (g (tout i) = mid i ∧ g (mid i) = tin i) := by
  have h := hg.1 (mid i)
  obtain ⟨v,hv⟩ := hg.2.surj (mid i)
  have he := hg.1 v
  rw [hv] at he
  have pred : g (tin i) = mid i ∨ g (tout i) = mid i := by
    rcases v with j|(j|j)
    · change j = i at he
      exact Or.inl (he ▸ hv)
    · exact False.elim he
    · change j = i at he
      exact Or.inr (he ▸ hv)
  have succ : g (mid i) = tin i ∨ g (mid i) = tout i := by
    cases e : g (mid i) with
    | inl j =>
      rw [e] at h
      change i = j at h
      exact Or.inl (congrArg tin h.symm)
    | inr t =>
      rw [e] at h
      cases t with
      | inl j => exact False.elim h
      | inr j =>
        change i = j at h
        exact Or.inr (congrArg tout h.symm)
  rcases pred with ha|ha <;> rcases succ with hb|hb
  · exact False.elim (hg.2.noPair ha hb (k := tout i) (by simp) (by simp))
  · exact Or.inl ⟨ha,hb⟩
  · exact Or.inr ⟨ha,hb⟩
  · exact False.elim (hg.2.noPair ha hb (k := tin i) (by simp) (by simp))

theorem along_out (hg : Tour (triple G) g) {i : V} (h : g (mid i) = tout i) :
    ∃ j, g (tout i) = tin j ∧ G i j := by
  have he := hg.1 (tout i)
  cases e : g (tout i) with
  | inl j => rw [e] at he; exact ⟨j,rfl,he⟩
  | inr t =>
    rw [e] at he
    cases t with
    | inl j =>
      change i = j at he
      subst j
      exact False.elim (hg.2.noPair h e (k := tin i) (by simp) (by simp))
    | inr j => exact False.elim he

theorem forward_of_one [Fintype V] (hg : Tour (triple G) g) {i : V} (h : g (mid i) = tout i) :
    ∀ j, g (mid j) = tout j := by
  let P := fun v : Triple V => g (mid (owner v)) = tout (owner v)
  have step : ∀ v, P v → P (g v) := by
    rintro (v|(v|v)) hv
    · rcases middle_forced hg v with h'|h'
      · rw [h'.1]; exact hv
      · exact False.elim (by have e := h'.2.symm.trans hv; contradiction)
    · change g (mid v) = tout v at hv
      rw [hv]
      exact hv
    · obtain ⟨j,hj,_⟩ := along_out (i := v) hg hv
      rw [hj]
      rcases middle_forced hg j with h'|h'
      · exact h'.2
      · have e := hg.2.inj (hj.trans h'.2.symm)
        have bad : (inr v : V ⊕ V) = inl j := inr.inj e
        cases bad
  exact fun j => hg.2 P step (mid i) h (mid j)

theorem extract_forward (hg : Tour (triple G) g) (h : ∀ i, g (mid i) = tout i) :
    Hamiltonian G := by
  let f := fun i => Classical.choose (along_out hg (h i))
  have e : g = along f := by
    funext v
    rcases v with i|(i|i)
    · rcases middle_forced hg i with ht|ht
      · exact ht.1
      · have eq := ht.2.symm.trans (h i)
        contradiction
    · exact h i
    · exact (Classical.choose_spec (along_out hg (h i))).1
  exact ⟨f,along_iff.mp (e ▸ hg)⟩

theorem reverse_tour {W : Type} [Fintype W] {H : DGraph W} (sym : ∀ i j, H i j → H j i)
    {f : W → W} (h : Tour H f) : ∃ g, Tour H g ∧ ∀ i, g (f i) = i := by
  let e := Equiv.ofBijective f ⟨h.2.inj,h.2.surj⟩
  have inv : ∀ i, e.symm (f i) = i := e.symm_apply_apply
  refine ⟨e.symm,⟨?_,?_⟩,inv⟩
  · intro i
    apply sym
    have hi := h.1 (e.symm i)
    rw [show f (e.symm i) = i from e.apply_symm_apply i] at hi
    exact hi
  · intro P hs i hi j
    by_contra hj
    have step : ∀ v, ¬P v → ¬P (f v) := by
      intro v hn hp
      exact hn ((inv v) ▸ hs _ hp)
    exact h.2 (fun v => ¬P v) step j hj i hi

theorem triple_iff [Fintype V] (G : DGraph V) : Hamiltonian (triple G) ↔ Hamiltonian G := by
  constructor
  · rintro ⟨g,hg⟩
    by_cases h : ∃ i, g (mid i) = tout i
    · obtain ⟨i,hi⟩ := h
      exact extract_forward hg (forward_of_one hg hi)
    · obtain ⟨f,hf,he⟩ := reverse_tour (triple_symm G) hg
      apply extract_forward hf
      intro i
      rcases middle_forced hg i with hi|hi
      · exact False.elim (h ⟨i,hi.2⟩)
      · rw [← hi.1,he]
  · rintro ⟨f,hf⟩
    exact ⟨along f,along_iff.mpr hf⟩

end DenseHC
