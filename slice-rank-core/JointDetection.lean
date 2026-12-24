module

public import JointOne
public import JointVariables

@[expose] public section
noncomputable section
namespace SliceCore.Block.JointKernel
open Classical Module Submodule

variable {k X Y I Z : Type} [Field k] [Fintype X] [Fintype Y] [Fintype I]

/-- The original generators are fixed while coefficients may be rational functions. -/
def liftGenerators (F : Type) [Field F] [Algebra k F] (g : I → X → Y → k) : I → X → Y → F :=
  fun i x y => algebraMap k F (g i x y)

/-- In the two-allowed-axis case a single generic row and column lose at most
`e` dimensions, assuming competitiveness over the rational function field. -/
theorem generic_pair (g : I → X → Y → k) (e : ℕ)
    (L : Submodule (JointField k X Y) (X → Y → JointField k X Y))
    (row : Z → X → Y → JointField k X Y) :
    let F := JointField k X Y
    let G := liftGenerators F g
    (∀ z, row z ∈ L ⊔ span F (Set.range G)) →
    (∀ (U : Submodule F (X → F)) (V : Submodule F (Y → F))
      (J : Type) [Fintype J] (u : J → I), Function.Injective u →
      (∀ z, row z ∈ L ⊔ (span F (Set.range (G ∘ u)) ⊔ cylinders U V)) →
      Fintype.card I ≤ Fintype.card J + (finrank F U + finrank F V) + e) →
    finrank F (kernel (span F (Set.range G)) (jointX k) (jointY k)) ≤ e := by
  intro F G given near
  refine kernel_of_replacements G L row _ _ e given near ?_
  rintro (i | j)
  · obtain ⟨D,dx,dy,dc⟩ := exists_partialX (Y := Y) k i
    refine ⟨D, ?_, fun a p q => dc (g a p q)⟩
    rintro (p | q) <;> simp [dx, dy]
  · obtain ⟨D,dy,dx,dc⟩ := exists_partialY (X := X) k j
    refine ⟨D, ?_, fun a p q => dc (g a p q)⟩
    rintro (p | q) <;> simp [dx, dy]

/-- One allowed axis: after `h` independent column tests the remaining
kernel costs at most `number of generators / h + e` dimensions. -/
theorem generic_columns (g : I → X → Y → k) (h e : ℕ) (pos : 0 < h)
    (L : Submodule (JointField k (Fin h × Y) Empty) (X → Y → JointField k (Fin h × Y) Empty))
    (row : Z → X → Y → JointField k (Fin h × Y) Empty) :
    let F := JointField k (Fin h × Y) Empty
    let G := liftGenerators F g
    let y : Fin h → Y → F := fun t j => jointX k (t,j)
    (∀ z, row z ∈ L ⊔ span F (Set.range G)) →
    (∀ (U : Submodule F (X → F)) (J : Type) [Fintype J] (u : J → I), Function.Injective u →
      (∀ z, row z ∈ L ⊔ (span F (Set.range (G ∘ u)) ⊔ cylinders U ⊥)) →
      Fintype.card I ≤ Fintype.card J + finrank F U + e) →
    finrank F (columnKernel (span F (Set.range G)) y) ≤ Fintype.card I / h + e := by
  intro F G y given near
  let W := span F (Set.range G)
  have dy : Partials W (columnKernel W y) (Function.uncurry y) (fun _ : Empty => 0) := by
    intro p
    obtain ⟨D,dx,_,dc⟩ := exists_partialX (Y := Empty) k p
    refine ⟨D, ?_, Empty.elim, fun A => derivative_span G D
      (fun a i j => dc (g a i j)) A.property.1⟩
    rintro ⟨t,j⟩
    exact dx (t,j)
  have cost := finrank_columns_le W y dy
  rw [Fintype.card_fin, Nat.mul_comm] at cost
  have price := fun U => Joint.local_price G (cylinders U ⊥) L row _ e given (near U)
  exact (finrank_columnKernel_le W y e price).trans (Nat.add_le_add
    ((Nat.le_div_iff_mul_le pos).mpr (cost.trans (finrank_range_le_card (R := F) G))) le_rfl)

#check generic_pair
#print axioms generic_pair
#check generic_columns
#print axioms generic_columns

end SliceCore.Block.JointKernel
