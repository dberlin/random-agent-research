module

public import DenseHCGraph
public import Mathlib.Data.Fintype.Sum

@[expose] public section

namespace DenseHC.Pad
open Sum
variable {V : Type}

abbrev Added (V : Type) := V ⊕ Unit
abbrev tip : Added V := inr ()

def link (a b i j : V) := (i = a ∧ j = b) ∨ (i = b ∧ j = a)

def subdivide (G : DGraph V) (a b : V) : DGraph (Added V)
  | inl i, inl j => G i j ∧ ¬link a b i j
  | inl i, inr _ => i = a ∨ i = b
  | inr _, inl j => j = a ∨ j = b
  | inr _, inr _ => False

theorem symm {G : DGraph V} {a b : V} (h : ∀ i j, G i j → G j i) :
    ∀ i j, subdivide G a b i j → subdivide G a b j i := by
  rintro (i|i) (j|j) he
  · exact ⟨h _ _ he.1, fun hl => he.2 (hl.elim (fun z => .inr ⟨z.2,z.1⟩) (fun z => .inl ⟨z.2,z.1⟩))⟩
  · exact he
  · exact he
  · exact he

variable {G : DGraph V} {a b : V}

/-- Keeping one orientation available makes the same lemma iterable. -/
def Available (G : DGraph V) (a b : V) :=
  Hamiltonian G → ∃ f, Tour G f ∧ f a = b

theorem insert (h : Available G a b) (c : V)
    (ca : c ≠ a) (cb : c ≠ b) (hc : Hamiltonian G) :
    ∃ g, Tour (subdivide G a b) g ∧ g (inl a) = tip := by
  classical
  obtain ⟨f,hf,hab⟩ := h hc
  let g : Added V → Added V := Sum.elim (fun i => if i = a then tip else inl (f i)) (fun _ => inl b)
  have ga : g (inl a) = tip := ite_eq_left rfl
  have gb : g tip = inl b := rfl
  refine ⟨g,⟨?_,?_⟩,ga⟩
  · rintro (i|⟨⟩)
    · by_cases hi : i = a
      · subst i
        rw [ga]
        exact Or.inl rfl
      · rw [show g (inl i) = inl (f i) from ite_eq_right hi]
        refine ⟨hf.1 i,?_⟩
        rintro (⟨e,_⟩|⟨rfl,he⟩)
        · exact hi e
        · exact hf.2.noPair hab he ca cb
    · exact Or.inr rfl
  · intro P hs i hi j
    have step (v : V) (hv : P (inl v)) : P (inl (f v)) := by
      by_cases he : v = a
      · subst v
        rw [hab,← gb,← ga]
        exact hs _ (hs _ hv)
      · rw [← show g (inl v) = inl (f v) from ite_eq_right he]
        exact hs _ hv
    have start : ∃ v, P (inl v) := by
      rcases i with v|⟨⟩
      · exact ⟨v,hi⟩
      · exact ⟨b,hs _ hi⟩
    obtain ⟨v,hv⟩ := start
    have all := hf.2 (fun u => P (inl u)) step v hv
    rcases j with u|⟨⟩
    · exact all u
    · change P tip
      rw [← ga]
      exact hs _ (all a)

theorem contract [Fintype V] (ab : G a b) (ba : G b a) (hne : a ≠ b)
    (hc : Hamiltonian (subdivide G a b)) : Hamiltonian G := by
  obtain ⟨g,hg⟩ := hc
  obtain ⟨v,hv⟩ : ∃ v, g tip = inl v := by
    cases he : g tip with
    | inl v => exact ⟨v,rfl⟩
    | inr u => exact False.elim (by have hh := hg.1 tip; rw [he] at hh; exact hh)
  have vt : v = a ∨ v = b := by have hh := hg.1 tip; rw [hv] at hh; exact hh
  let drop : Added V → V := Sum.elim id (fun _ => v)
  let f := fun i => drop (g (inl i))
  refine ⟨f,?_,?_⟩
  · intro i
    have he := hg.1 (inl i)
    change G i (drop (g (inl i)))
    cases e : g (inl i) with
    | inl j => rw [e] at he; exact he.1
    | inr u =>
      rw [e] at he
      have ne : i ≠ v := by
        intro eqiv
        subst v
        have aux (k : V) (hk : k ≠ i) : False :=
          hg.2.noPair e hv (k := inl k) (fun eq => hk (inl.inj eq)) (by simp)
        by_cases eq : a = i
        · exact aux b (by rw [← eq]; exact Ne.symm hne)
        · exact aux a eq
      change i = a ∨ i = b at he
      change G i v
      rcases he with rfl|rfl <;> rcases vt with rfl|rfl <;> first | exact ab | exact ba | exact False.elim (ne rfl)
  · intro P hs i hi j
    have step : ∀ u, P (drop u) → P (drop (g u)) := by
      rintro (u|⟨⟩) hu
      · exact hs u hu
      · rw [show g (inr ()) = inl v from hv]
        exact hu
    exact hg.2 (P ∘ drop) step (inl i) hi (inl j)

end DenseHC.Pad
