module

public import BandGeometryCount

@[expose] public section
noncomputable section
namespace SliceCore.Block.Band.Geometry
open Classical TensorBasis Module
variable {F J : Type} [Field F] {C q m p d : ℕ}

abbrev Output (C q : ℕ) := Σ i : Index q, Fin (price C q i)

def target {S U : Submodule F (Grid m p d → F)} (C : ℕ) (H : Presentation S U q) (u : Grid m p d) :=
  required C q (finrank F H.X + finrank F H.Y + finrank F H.Z)
    (pair (finrank F H.X) (finrank F H.Y) (finrank F H.Z))
    (u.1.val+1) (u.2.1.val+1) (u.2.2.val+1)

/-- Conditional compression on the actual finite tensor grid. Only the three
singleton restrictions must be faithful; there are no assumed price, order,
cover, or conditional rank inequalities. -/
theorem probe [Fintype J] (hc : C ≤ 27) (hq : 0 < q) (B : Subfield F) [Infinite B]
    (S U : J → Submodule F (Grid m p d → F)) (H : ∀ j, Presentation (S j) (U j) q)
    (init : ∀ j, initial (H j).X ∧ initial (H j).Y ∧ initial (H j).Z) :
    ∃ P : (Grid m p d → F) →ₗ[F] (Output C q → F),
      (∀ j T, T ∈ U j → P T = 0 → ∀ u, target C (H j) u → T u = 0) ∧
      (∀ T : Grid m p d → F, (∀ x, T x ∈ B) → ∀ i, P T i ∈ B) ∧
      (Fintype.card (Output C q) : ℝ) ≤
        7193/24696 * √((C : ℝ)/27) * (q : ℝ)^3 * √q + 200 * (q : ℝ)^3 := by
  let A j := Classical.choice (axis_cut (H j).X)
  let D j := Classical.choice (axis_cut (H j).Y)
  let E j := Classical.choice (axis_cut (H j).Z)
  obtain ⟨P,test,baseField,card⟩ := tensor_portions B S U H A D E (cells C q m p d)
    (fun j => relevant C (H j)) (fun _ => need_lower ..) (predecessors hq) (price C q)
    (fun i j hi => portion_price hq (H j) (A j) (D j) (E j)
      (init j).1 (init j).2.1 (init j).2.2 i hi)
  refine ⟨P,?_,baseField,by unfold Output; rw [card]; exact price_sum C q hq⟩
  intro j T ht hz u hu
  obtain ⟨i,h,mem⟩ := cover hc hq u hu
  exact test j T ht hz i h u mem

#check probe
#print axioms probe
end SliceCore.Block.Band.Geometry
