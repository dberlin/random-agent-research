module

public import DenseHCSensitive
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Sigma

@[expose] public section

namespace DenseHC

variable {I B V : Type} [Fintype V]

noncomputable def volume (G : DGraph V) : ℕ := ∑ v, Nat.card {u // G v u}

theorem SameDegrees.volume_eq {G H : DGraph V} (h : SameDegrees G H) : volume G = volume H :=
  Finset.sum_congr rfl (fun i _ => (h i).1)

theorem volume_matrix (x : V × V → Bool) : volume (graphOf x) = Fintype.card {e // x e = true} := by
  classical
  let e : (Σ i : V, {j // x (i,j) = true}) ≃ {p // x p = true} :=
    { toFun := fun q => ⟨(q.1,q.2.val),q.2.property⟩
      invFun := fun p => ⟨p.val.1,p.val.2,p.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_congr e,Fintype.card_sigma]
  unfold volume graphOf
  exact Finset.sum_congr rfl fun _ _ => Nat.card_eq_fintype_card

variable [Fintype I] [Fintype B] [Nontrivial I]

theorem SignedReduction.dense {u : Bool} (r : SignedReduction I B V u) (words : I ↪ (B → Bool)) :
    Fintype.card I * Fintype.card B ≤ 2 * volume (graphOf (r.p (fun _ => false))) := by
  classical
  let z : I × B → Bool := fun _ => false
  let o : I × B → Bool := fun _ => true
  have all := fun a => r.signed.sensitive words (F := fun x => Hamiltonian (graphOf x)) r.correct a
  let pos := fun a => Classical.choose (all a)
  have sens : ∀ a x y, x a ≠ y a → r.p x (pos a) ≠ r.p y (pos a) :=
    fun a => Classical.choose_spec (all a)
  have inj : Function.Injective pos := by
    intro a b he
    obtain ⟨c,v,hc⟩ := r.signed (pos a)
    have eq (t : I × B) (ht : pos t = pos a) : t = c := by
      by_contra hn
      let y := fun i => decide (i = t)
      have h := sens t z y (by simp [z,y])
      rw [ht,hc,hc] at h
      exact h (by simp [z,y,Ne.symm hn])
    exact (eq a rfl).trans (eq b he.symm).symm
  let P := {e // r.p z e = true}
  let Q := {e // r.p o e = true}
  have hit (a) (h : ¬r.p z (pos a) = true) : r.p o (pos a) = true := by
    have h' := sens a z o (by simp [z,o])
    have hz := Bool.eq_false_iff.mpr h
    rw [hz] at h'
    cases hb : r.p o (pos a) with
    | false => exact False.elim (h' hb.symm)
    | true => rfl
  let out : I × B → P ⊕ Q := fun a => if h : r.p z (pos a) = true then
    Sum.inl ⟨pos a,h⟩ else Sum.inr ⟨pos a,hit a h⟩
  let forget : P ⊕ Q → V × V := Sum.elim Subtype.val Subtype.val
  have proj (a) : forget (out a) = pos a := by unfold out; split <;> rfl
  have hi : Function.Injective out := by
    intro a b he
    apply inj
    rw [←proj,←proj,he]
  have h := Fintype.card_le_of_injective out hi
  rw [Fintype.card_prod,Fintype.card_sum] at h
  change Fintype.card I * Fintype.card B ≤ Fintype.card {e // r.p z e = true} +
    Fintype.card {e // r.p o e = true} at h
  rw [←volume_matrix,←volume_matrix,(r.fixed o).volume_eq] at h
  rw [two_mul]
  exact h

end DenseHC
