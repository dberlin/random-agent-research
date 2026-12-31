module

public import CoverWitness

@[expose] public section
noncomputable section
namespace Multi.CoverScan
open Exec Classical

/-- The last field of the extractor is literally the verifier certificate,
    not a second encoding of the same gate functions. -/
lemma gate_payload {n : ℕ} (v : Check.Data) (S : Fin n → Finset v.D)
    (A : Finset (Finset v.D)) (E : Finset (Finset (Fin n)))
    (a : Equiv.Perm (Fin A.card)) (b : Equiv.Perm (Fin E.card)) :
    let z := matrix S A E (v.l.map readBits)
    block (z.reorder a b (Equiv.refl _) (verifierRows v)).gateAt = v.pack := by
  intro _
  let gates := v.l.map readBits
  let row := fun j : Fin (rows v.D) => (Fintype.equivFin v.Row).symm (verifierRows v j)
  change block (fun (t : Fin gates.length) (j : Fin (rows v.D)) =>
    gates.get t (row j).1 (row j).2) = v.pack
  have hg : gates.length = v.l.length := List.length_map _
  have hh : rows v.D = v.height := row_count v
  unfold block Check.Data.pack
  apply List.ext_getElem
  · simp only [List.length_ofFn,List.length_map,List.length_range,gates,hh]
  intro i hi _
  rw [List.length_ofFn] at hi
  let p := finProdFinEquiv.symm (⟨i,hi⟩ : Fin (gates.length * rows v.D))
  let k : Fin v.l.length := finCongr hg p.1
  let r : Fin v.height := finCongr hh p.2
  have index : r.val + v.height * k.val = i := by
    change p.2.val + v.height * p.1.val = i
    rw [← hh]
    exact congrArg Fin.val (finProdFinEquiv.apply_symm_apply (⟨i,hi⟩ : Fin (gates.length * rows v.D)))
  have address := v.array_get v.l k r
  rw [index] at address
  rw [List.getElem_ofFn,List.getElem_map,List.getElem_range]
  apply decide_eq_decide.mpr
  refine Iff.trans ?_ address.symm
  change ((v.l.map readBits).get p.1)
    ((Fintype.equivFin v.Row).symm (verifierRows v p.2)).1
    ((Fintype.equivFin v.Row).symm (verifierRows v p.2)).2 ↔ _
  rw [verifier_row,List.get_eq_getElem,List.getElem_map]
  rfl

end Multi.CoverScan
