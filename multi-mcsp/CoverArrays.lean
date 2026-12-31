module

public import CoverTargets

@[expose] public section
noncomputable section
namespace Multi.CoverScan.Source
open Exec Classical

lemma compute_aux {X : Type} {z : X → Source} {Γ : X → Env} {k : ℕ}
    {r : ∀ x, Fin (z x).layout.h} {i : ∀ x, Fin (aux (z x).n).card}
    (under : Under Γ ports z k) (hi : N Γ (fun x => (i x).val))
    (hr : N Γ (fun x => (r x).val)) : P Γ (fun x => (z x).layout.auxAt (i x) (r x)) := by
  have mask := (row_address (r:=r) under hr).1
  refine (Exec.auxAt (under.lift vertices) (fun x => (z x).hn) hi
    (fun x => ((z x).row (r x)).2) mask (fun x => ((z x).row (r x)).1)).congr ?_
  intro x
  let d := (z x).data
  let v := (Fintype.equivFin d.Row).symm (verifierRows d (r x))
  let a := (enumerate (aux (z x).n) (auxOrder (z x).n (i x))).val
  change _ ↔ mono a v.1 v.2
  have eq : v = (z x).row (r x) := verifier_row d _
  rw [eq,List.getElem?_map,auxOrder_at]
  constructor
  · rintro ⟨u,hu,hit⟩
    have he : printBits (mono a) = u := Option.some.inj hu
    rw [← he] at hit
    exact of_decide_eq_true hit
  · exact fun h => ⟨_,rfl,decide_eq_true h⟩

/-- Flatten only at the writer interface. The zero-based address is
    column * height + row in both arrays. -/
def serial {c : Source → ℕ} (M : ∀ z : Source, Fin (c z) → Fin z.layout.h → Prop) :=
  let size := fun z => c z * z.layout.h
  P (ext ports size) (fun y => M y.1 (finProdFinEquiv.symm y.2).1 (finProdFinEquiv.symm y.2).2)

lemma edge_array : serial (c:=fun z => z.E.card) (fun z => z.layout.edgeAt) := by
  let size := fun z : Source => z.E.card * z.layout.h
  have under : Under (ext ports size) ports (fun y => y.1) 1 := by
    intro y j; rw [Nat.add_comm]; rfl
  exact compute_edge (X:=Σ z, Fin (size z)) (z:=fun y => y.1)
    (i:=fun y => (finProdFinEquiv.symm y.2).1)
    (r:=fun y => (finProdFinEquiv.symm y.2).2) under
    ((N.idx ports size).div (height.up size)) ((N.idx ports size).mod (height.up size))

lemma aux_array : serial (c:=fun z => (aux z.n).card) (fun z => z.layout.auxAt) := by
  let size := fun z : Source => (aux z.n).card * z.layout.h
  have under : Under (ext ports size) ports (fun y => y.1) 1 := by
    intro y j; rw [Nat.add_comm]; rfl
  exact compute_aux (X:=Σ z, Fin (size z)) (z:=fun y => y.1)
    (i:=fun y => (finProdFinEquiv.symm y.2).1)
    (r:=fun y => (finProdFinEquiv.symm y.2).2) under
    ((N.idx ports size).div (height.up size)) ((N.idx ports size).mod (height.up size))

end Multi.CoverScan.Source
