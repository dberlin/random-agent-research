module

public import DenseHCTable
public import DenseHCHeadline

@[expose] public section

namespace DenseHC
open Sum

variable {I B U V : Type} [LinearOrder I]

theorem graph_matrix {A : Type} (G : (A → Bool) → DGraph V) (x : A → Bool) :
    graphOf (matrix G x) = G x := by
  funext i j
  simp [matrix,graphOf]

noncomputable def directedReduction [Fintype V] [Nonempty (I × B)]
    (G : (I × B → Bool) → DGraph V) (h : Uniform G)
    (he : ∀ x, Hamiltonian (G x) ↔ ¬Distinct x) : SignedReduction I B V false where
  p := matrix G
  signed := h.signed
  legal x := by
    rw [graph_matrix]
    exact ⟨h.simple x,by simp⟩
  fixed x := by simpa only [graph_matrix] using h.fixed x
  correct x := by rw [graph_matrix,he]

namespace Packing
variable (p : Packing I B U)

abbrev Witness (I B : Type) [LinearOrder I] := {ij : I × I // ij.1 < ij.2} × (B → Bool)
abbrev Sp (U : Type) := Side U ⊕ Side U
abbrev Sat (U : Type) := (U × Bool) ⊕ (U × Bool)

def masks (w : Witness I B) : Sp U → Prop :=
  Sum.elim (p.select w.1.val.1 w.2) (p.select w.1.val.2 w.2)

def twinGo (x : I × B → Bool) := beside (p.enter x) (p.enter x)

omit [LinearOrder I] in
theorem twin_sub (x : I × B → Bool) : ∀ i b, p.twinGo x i b → beside p.ret p.ret i b := by
  rintro (i|i) (b|b) h
  · exact p.enter_sub x i b h
  · exact False.elim h
  · exact False.elim h
  · exact p.enter_sub x i b h

theorem witness_iff (x : I × B → Bool) :
    (∃ w, Routing (p.twinGo x) (p.masks w)) ↔ ¬Distinct x := by
  rw [← p.two_searches x]
  constructor
  · rintro ⟨⟨⟨⟨i,j⟩,hij⟩,z⟩,h⟩
    change Routing (beside (p.enter x) (p.enter x)) (Sum.elim (p.select i z) (p.select j z)) at h
    rw [routing_beside,routing_test,routing_test] at h
    exact ⟨i,j,z,hij,h⟩
  · rintro ⟨i,j,z,hij,hi,hj⟩
    refine ⟨⟨⟨(i,j),hij⟩,z⟩,?_⟩
    exact (routing_beside (p.enter x) (p.enter x) (p.select i z) (p.select j z)).mpr
      ⟨(p.routing_test x i z).mpr hi,(p.routing_test x j z).mpr hj⟩

variable [Fintype U] [Nonempty (I × B)]

/-- Controller correctness is a statement about addresses and masks only.
    It is independent of all data bits and of Hamiltonicity. -/
def Implements {O M X : Type} (c : Controller (Sp U) O M X) : Prop :=
  ∀ a, (∃ x, c.accepts x ∧ (fun s => Lit x (c.output s)) = a) ↔ ∃ w, p.masks w = a

theorem compile_reduction {O M X : Type} [Fintype O] [Fintype M] [Fintype X] [Nonempty X]
    (c : Controller (Sp U) O M X) (ok : p.Implements c) :
    ∃ (V : Type) (_ : Fintype V), Fintype.card V = Controller.cost (Sp U) (Sat U) O M X ∧
      Nonempty (SignedReduction I B V false) := by
  obtain ⟨V,fv,G,hs,hg,he⟩ := c.compile (p.enter_balanced.parallel p.enter_balanced)
    (beside p.ret p.ret) p.twin_sub
  refine ⟨V,fv,hs,⟨directedReduction G hg ?_⟩⟩
  intro y
  rw [he,←p.witness_iff y]
  constructor
  · rintro ⟨x,hx,hr⟩
    obtain ⟨w,hw⟩ := (ok _).mp ⟨x,hx,rfl⟩
    exact ⟨w,hw.symm ▸ hr⟩
  · rintro ⟨w,hr⟩
    obtain ⟨x,hx,ha⟩ := (ok _).mpr ⟨w,rfl⟩
    exact ⟨x,hx,ha.symm ▸ hr⟩

/-- Unconditional finite instantiation. The explicit truth table is not the
    economical factored controller of the paper. -/
theorem finite_reduction [Fintype I] [Fintype B] [Nonempty U] (pack : Packing I B U) :
    ∃ (V : Type) (_ : Fintype V), Nonempty (SignedReduction I B V false) := by
  classical
  have ok : pack.Implements (Table.controller pack.masks) := by
    intro a
    exact Table.realizes pack.masks (fun b => b = a)
  obtain ⟨V,fv,_,r⟩ := pack.compile_reduction _ ok
  exact ⟨V,fv,r⟩

end Packing
end DenseHC
