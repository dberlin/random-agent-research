module

public import CoverCertificate
public import Enumerate

@[expose] public section
noncomputable section
namespace Multi.CoverScan
open Exec Classical

/-- A positional ordering for the auxiliary supports already enumerated
    by the reduction. Only its specification is used in the compiler. -/
def auxOrder (n : ℕ) : Equiv.Perm (Fin (aux n).card) :=
  let l := ordered index (aux n)
  let len : l.length = (aux n).card := ordered_length ..
  let f : Fin (aux n).card → ↥(aux n) := fun i =>
    ⟨l.get (i.cast len.symm),(ordered_mem ..).mp (List.get_mem ..)⟩
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr (by
    refine ⟨?_,by rw [Fintype.card_fin,Fintype.card_coe]⟩
    intro x
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp ((ordered_mem index _ _).mpr x.property)
    exact ⟨i.cast len,Subtype.ext hi⟩))
  e.trans (enumerate (aux n)).symm

lemma auxOrder_at (n : ℕ) (i : Fin (aux n).card) :
    (ordered index (aux n))[i.val]? = some (enumerate (aux n) (auxOrder n i)).val := by
  rw [List.getElem?_eq_getElem (by simpa only [ordered_length] using i.isLt)]
  unfold auxOrder
  rw [Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

/-- Semantic indexing of the valid tapes, not a store accessible to the
    program. Even the number of gates is absent from the tape header. -/
structure Source where
  n : ℕ
  hn : 2 ≤ n
  E : Finset (Finset (Fin n))
  order : Equiv.Perm (Fin E.card)
  payload : List Bool

namespace Source
variable (z : Source)

abbrev data := witness z.E 0 []

abbrev layout := (matrix (code z.n) (aux z.n) z.E []).reorder (auxOrder z.n) z.order
  (Equiv.refl _) (verifierRows z.data)

def incidence := block z.layout.incidence

def raw := TM.pair (TM.unary z.n) (TM.pair z.incidence z.payload)

def ports := tapeEnv (TM.unary z.n) z.incidence

lemma vertices : N ports n :=
  (N.read (Γ:=ports) 0 (N.const 0)).congr fun x => TM.unary_length x.n

lemma edges : N ports (fun x => x.E.card) := by
  refine ((N.read 2 (N.const 0)).div vertices).congr fun x => ?_
  change x.incidence.length / x.n = _
  rw [incidence,block_length]
  exact Nat.mul_div_cancel _ (by have := x.hn; change 0 < x.n; omega)

lemma height : N ports (fun x => x.layout.h) := by
  refine ((N.const 2).mul (masks vertices hn)).congr ?_
  intro x
  exact (row_count x.data).symm

lemma auxiliaries : N ports (fun x => (aux x.n).card) := sizeAux vertices hn

lemma gate_count (l : List (Bits (CodeBit z.n))) (s : ℕ) :
    (witness z.E s l).pack.length / z.layout.h = l.length := by
  rw [Check.Data.pack_length]
  change l.length * z.data.height / rows z.data.D = _
  rw [row_count z.data]
  exact Nat.mul_div_cancel _ (by unfold Check.Data.height; positivity)

end Source
end Multi.CoverScan
