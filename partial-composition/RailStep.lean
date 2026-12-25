module
public import ExactRails

@[expose] public section
namespace PartialComposition.Secret.Linear
open Unbounded
open scoped Classical
noncomputable section

/-- Give each old variable its own slot, using one fixed row in that slot.
    Even unrestricted competing choices must use that whole row. -/
theorem Rails.step_slots {N t : ℕ} {l : List ℕ} {A : Type} [Fintype A] {v : Valid N}
    {f : Promise (Cube A)} (r : Rails v l f) (room : inputs N l < 2^labels N)
    (cap : Fintype.card A ≤ weight (bits N) l) :
    ∃ r' : Rails v (t :: l) (andLift (Group N) f), ∀ i,
      ∃ (s : Fin (weight (bits N) l)) (j : Group N) (z : Letter t),
        s.val < Fintype.card A ∧
        r'.wire i = (flatten N t (weight (bits N) l) ((s,()),j,z)).val := by
  let slot : A ↪ Fin (weight (bits N) l) :=
    (Fintype.equivFin A).toEmbedding.trans (Fin.castLEEmb cap)
  let digit : Digit N t := (0, fun _ => ((halves t) ⟨0, by unfold alphabet; positivity⟩).2)
  let pack := flatten N t (weight (bits N) l)
  let wire (z : A × Group N) :=
    (pack ((slot z.1, ()), z.2, symbol v t (r.wire z.1) digit z.2)).val
  refine ⟨⟨wire, ?_, fun z => (pack ((slot z.1, ()), z.2,
    symbol v t (r.wire z.1) digit z.2)).isLt, ?_⟩,
    fun i => ⟨slot i.1, i.2, symbol v t (r.wire i.1) digit i.2,
      (Fintype.equivFin A i.1).isLt, rfl⟩⟩
  · intro z w e
    have h := pack.injective (Fin.ext (show (pack ((slot z.1, ()), z.2,
      symbol v t (r.wire z.1) digit z.2)).val = (pack ((slot w.1, ()), w.2,
      symbol v t (r.wire w.1) digit w.2)).val from e))
    exact Prod.ext (slot.injective (congrArg (fun u => u.1.1) h)) (congrArg (fun u => u.2.1) h)
  intro x b hx
  let y : Cube A := fun a => @decide (∀ j, x (a,j) = true) (Classical.propDecidable _)
  have all_on (i : A) : y i = true ↔ ∀ j, x (i,j) = true := by simp [y]
  obtain ⟨c,hit,col,uniq⟩ := r.legal y b hx
  choose a key active using hit
  refine ⟨(c, fun p => (slot (a p), digit)), ?_, col, ?_⟩
  · rintro ⟨p,j⟩
    refine ⟨(a p,j), ?_, (all_on _).mp (active p) j⟩
    change (pack ((slot (a p), ()), j, symbol v t (keyAt v l c p) digit j)).val = _
    rw [key p]
  rintro ⟨d,u⟩ hd
  have read (p : Place N l) : ∃ i, keyAt v l d p = r.wire i ∧ y i = true ∧
      u p = (slot i, digit) := by
    have parts (j : Group N) : ∃ i, (u p).1 = slot i ∧
        symbol v t (keyAt v l d p) (u p).2 j = symbol v t (r.wire i) digit j ∧
        x (i,j) = true := by
      obtain ⟨⟨i,k⟩,e,onBit⟩ := hd (p,j)
      have eq : (((u p).1,()),j,symbol v t (keyAt v l d p) (u p).2 j) =
          ((slot i,()),k,symbol v t (r.wire i) digit k) := pack.injective (Fin.ext e)
      have jk : j = k := congrArg (fun z => z.2.1) eq
      subst k
      exact ⟨i, congrArg (fun z => z.1.1) eq, congrArg (fun z => z.2.2) eq, onBit⟩
    obtain ⟨i,si,_,_⟩ := parts ⟨0, by unfold groups; positivity⟩
    have row (j : Group N) : symbol v t (keyAt v l d p) (u p).2 j =
        symbol v t (r.wire i) digit j ∧ x (i,j) = true := by
      obtain ⟨k,sk,h⟩ := parts j
      exact slot.injective (sk.symm.trans si) ▸ h
    obtain ⟨addr,dig⟩ := recover_digit v (lt_of_le_of_lt (key_lt v l d p) room)
      (lt_of_le_of_lt (r.bound i) room) (d := (u p).2) (d' := digit) (fun j => (row j).1)
    exact ⟨i, addr, (all_on i).mpr (fun j => (row j).2), Prod.ext si dig⟩
  have dc := uniq d fun p => by
    obtain ⟨i,e,h,_⟩ := read p
    exact ⟨i,e,h⟩
  subst d
  refine Prod.ext rfl (funext fun p => ?_)
  obtain ⟨i,e,_,h⟩ := read p
  rw [r.inj (e.symm.trans (key p))] at h
  exact h

#check Rails.step_slots
#print axioms Rails.step_slots
end
end PartialComposition.Secret.Linear
