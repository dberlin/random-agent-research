module

public import Small

/-! A matching sends its column set to its row set. For each block, one
permutation exchanges the two differences and fixes the common indices.
After this relabeling each matching is a permutation of its column set. -/

@[expose] public section
namespace DetOrbit.Block
open Finset Equiv
noncomputable section
variable {d : ℕ}
abbrev Idx (d : ℕ) := Finset (Fin d)

def Bridges (P Q : Idx d) (u : Perm (Fin d)) : Prop :=
  (∀ x ∈ P, u x ∈ Q) ∧ (∀ x ∈ Q, u x ∈ P) ∧ (∀ x, x ∉ P → x ∉ Q → u x = x)

private theorem exists_bridge (P Q : Idx d) (hd : Disjoint P Q) (hc : P.card = Q.card) :
    ∃ u, Bridges P Q u := by
  let e : ↥P ≃ ↥Q := Fintype.equivOfCardEq (by simpa using hc)
  let g := fun x : Fin d => if h : x ∈ P then (e ⟨x,h⟩).val
    else if h : x ∈ Q then (e.symm ⟨x,h⟩).val else x
  have hP (x) (hx : x ∈ P) : g x = (e ⟨x,hx⟩).val := dite_eq_left hx
  have hQ (x) (hx : x ∈ Q) : g x = (e.symm ⟨x,hx⟩).val := by
    simp only [g,dite_eq_right (disjoint_right.mp hd hx),dite_eq_left hx]
  have h₀ (x) (hp : x ∉ P) (hq : x ∉ Q) : g x = x := by simp [g,hp,hq]
  have hinv : Function.Involutive g := by
    intro x
    by_cases hp : x ∈ P
    · rw [hP x hp,hQ _ (e ⟨x,hp⟩).property,e.symm_apply_apply]
    by_cases hq : x ∈ Q
    · rw [hQ x hq,hP _ (e.symm ⟨x,hq⟩).property,e.apply_symm_apply]
    rw [h₀ x hp hq,h₀ x hp hq]
  refine ⟨Equiv.ofBijective g hinv.bijective,?_,?_,h₀⟩
  · intro x hx
    change g x ∈ Q
    rw [hP x hx]; exact Subtype.property _
  · intro x hx
    change g x ∈ P
    rw [hQ x hx]; exact Subtype.property _

open scoped Classical in
def bridge (P Q : Idx d) : Perm (Fin d) :=
  if h : ∃ u, Bridges P Q u then h.choose else 1

theorem spec (P Q : Idx d) (hd : Disjoint P Q) (hc : P.card = Q.card) :
    Bridges P Q (bridge P Q) := by
  have h := exists_bridge P Q hd hc
  rw [bridge,dite_eq_left h]; exact h.choose_spec

/-- A perfect matching from columns `cols` to rows `rows`. The action of
`perm` outside `cols` is immaterial and can be any bijective completion. -/
structure Matching (D : Finset (Fin d × Fin d)) where
  cols : Idx d
  perm : Perm (Fin d)
  valid : ∀ j ∈ cols, (perm j,j) ∈ D

namespace Matching
variable {D : Finset (Fin d × Fin d)} (a : Matching D)

def rows := a.cols.image a.perm
def plus := a.rows \ a.cols
def minus := a.cols \ a.rows
def core := a.rows ∩ a.cols

theorem size : a.plus.card = a.minus.card := by
  have he : a.rows.card = a.cols.card := card_image_of_injective _ a.perm.injective
  rw [plus,minus,card_sdiff,card_sdiff,inter_comm,he]

theorem separate : Disjoint a.plus a.minus := by
  simp only [disjoint_left,plus,minus,mem_sdiff]; tauto

private theorem inside {u : Perm (Fin d)} (hu : Bridges a.plus a.minus u) (x : Fin d)
    (hx : x ∈ a.cols) : u (a.perm x) ∈ a.cols := by
  have hr : a.perm x ∈ a.rows := mem_image_of_mem _ hx
  by_cases hc : a.perm x ∈ a.cols
  · rw [hu.2.2 _ (fun h => (mem_sdiff.mp h).2 hc) (fun h => (mem_sdiff.mp h).2 hr)]
    exact hc
  exact (mem_sdiff.mp (hu.1 _ (mem_sdiff.mpr ⟨hr,hc⟩))).1

theorem supported {u : Perm (Fin d)} (hu : Bridges a.plus a.minus u) :
    ∃ v : Perm (Fin d), ∀ x, v x = if x ∈ a.cols then u (a.perm x) else x := by
  let f := fun x => if x ∈ a.cols then u (a.perm x) else x
  have hi : Function.Injective f := by
    intro x y h
    by_cases hx : x ∈ a.cols <;> by_cases hy : y ∈ a.cols <;> simp only [f,hx,hy,ite_true,ite_false] at h
    · exact a.perm.injective (u.injective h)
    · exact (hy (h ▸ a.inside hu x hx)).elim
    · exact (hx (h.symm ▸ a.inside hu y hy)).elim
    · exact h
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi),fun _ => rfl⟩

def leftPerm : Perm (Fin d) :=
  (a.supported (spec _ _ a.separate a.size)).choose

def rightPerm : Perm (Fin d) :=
  have h := spec _ _ a.separate.symm a.size.symm
  (a.supported (u := bridge a.minus a.plus) ⟨h.2.1,h.1,fun x hp hq => h.2.2 x hq hp⟩).choose

theorem left_apply (x : Fin d) : a.leftPerm x =
    if x ∈ a.cols then bridge a.plus a.minus (a.perm x) else x :=
  (a.supported (spec _ _ a.separate a.size)).choose_spec x

theorem right_apply (x : Fin d) : a.rightPerm x =
    if x ∈ a.cols then bridge a.minus a.plus (a.perm x) else x := by
  have h := spec _ _ a.separate.symm a.size.symm
  exact (a.supported (u := bridge a.minus a.plus)
    ⟨h.2.1,h.1,fun y hp hq => h.2.2 y hq hp⟩).choose_spec x

theorem right_mem {x : Fin d} (hx : x ∈ a.cols) : a.rightPerm x ∈ a.cols := by
  by_contra hn
  have he : a.rightPerm (a.rightPerm x) = a.rightPerm x := by
    rw [right_apply a (a.rightPerm x),ite_eq_right hn]
  exact hn ((a.rightPerm.injective he).symm ▸ hx)

theorem bridge_fixed {x : Fin d} (hp : x ∉ a.plus) (hq : x ∉ a.minus) :
    bridge a.plus a.minus x = x := (spec _ _ a.separate a.size).2.2 x hp hq

end Matching
end
end DetOrbit.Block
