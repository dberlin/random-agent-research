module

public import DenseHCHeadline
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Basic

@[expose] public section

namespace DenseHC

/-- A single bit changes distinctness on a suitable list. -/
theorem distinct_sensitive {I B : Type} [Nontrivial I] (words : I ↪ (B → Bool)) (a : I × B) :
    ∃ x y : I × B → Bool, Distinct x ∧ ¬Distinct y ∧ ∀ b, x b ≠ y b → b = a := by
  classical
  obtain ⟨i,k⟩ := a
  obtain ⟨j,ne⟩ := exists_ne i
  let v : B → Bool := fun h => if h = k then !words i h else words i h
  have hv : words i ≠ v := by
    intro he
    have hh := congrFun he k
    simp [v] at hh
  let e := Equiv.swap (words j) v
  let x : I × B → Bool := fun p => e (words p.1) p.2
  let y : I × B → Bool := fun p => if p.1 = i then v p.2 else x p
  have hi : e (words i) = words i := Equiv.swap_apply_of_ne_of_ne (words.injective.ne ne.symm) hv
  have hj : e (words j) = v := Equiv.swap_apply_left _ _
  refine ⟨x,y,?_,?_,?_⟩
  · intro r s h
    exact words.injective (e.injective h)
  · intro distinct
    apply ne
    apply @distinct j i
    funext h
    simp [y,x,ne,hj]
  · rintro ⟨r,h⟩ hn
    by_cases he : r = i
    · subst r
      by_cases hh : h = k
      · rw [hh]
      · exact False.elim (hn (by simp [x,y,hi,v,hh]))
    · exact False.elim (hn (by simp [y,he]))

theorem Signed.sensitive {I B E : Type} [Nontrivial I] (words : I ↪ (B → Bool))
    {p : (I × B → Bool) → E → Bool} (hp : Signed p)
    {F : (E → Bool) → Prop} (ok : ∀ x, F (p x) ↔ ¬Distinct x) (a : I × B) :
    ∃ e, ∀ x y, x a ≠ y a → p x e ≠ p y e := by
  obtain ⟨x,y,hx,hy,hxy⟩ := distinct_sensitive words a
  have neq : p x ≠ p y := by
    intro h
    exact (ok x).mp (h.symm ▸ (ok y).mpr hy) hx
  obtain ⟨e,he⟩ := Function.ne_iff.mp neq
  obtain ⟨b,u,hu⟩ := hp e
  rw [hu,hu] at he
  have hb := hxy b (fun eq => he (congrArg u eq))
  subst b
  refine ⟨e,?_⟩
  intro z w hw
  rw [hu,hu]
  have inj : Function.Injective u := by
    intro b c h
    cases b <;> cases c <;> first | rfl | (
      exfalso
      apply he
      cases x a <;> cases y a <;> simp [h])
  exact inj.ne hw

end DenseHC
