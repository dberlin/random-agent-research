module

public import JointOne
public import JointDescent
public import JointFinish

@[expose] public section
noncomputable section
namespace SliceCore.Block.JointKernel
open Classical Module Submodule

variable {k X Y I Z : Type} [Field k] [Fintype X] [Fintype Y] [Fintype I]

/-- Two allowed axes. Competitors and original fibres are over the base
field. Only the evaluation and its kernel use rational coefficients. -/
theorem generic_pair (g : I → X → Y → k) (e : ℕ)
    (L : Submodule k (X → Y → k)) (row : Z → X → Y → k)
    (given : ∀ z, row z ∈ L ⊔ span k (Set.range g))
    (near : ∀ (U : Submodule k (X → k)) (V : Submodule k (Y → k))
      (J : Type) [Fintype J] (u : J → I), Function.Injective u →
      (∀ z, row z ∈ L ⊔ (span k (Set.range (g ∘ u)) ⊔ cylinders U V)) →
      Fintype.card I ≤ Fintype.card J + (finrank k U + finrank k V) + e) :
    let F := JointField k X Y
    let G := liftGenerators F g
    finrank F (kernel (span F (Set.range G)) (jointX k) (jointY k)) ≤ e := by
  intro F G
  apply finrank_kernel_le _ _ _ _ _ e
  · intro U V
    let m := finiteOrder (X ⊕ Y)
    refine (specialize_price m g U V).trans ?_
    rw [← finrank_initialSpace m U, ← finrank_initialSpace m V]
    exact Joint.local_price g _ L row _ e given (near _ _)
  · intro i
    obtain ⟨D,dx,dy,dc⟩ := exists_partialX (Y := Y) k i
    exact ⟨D, dx, dy, fun A => derivative_span G D (fun a p q => dc (g a p q)) A.property.1⟩
  · intro j
    obtain ⟨D,dy,dx,dc⟩ := exists_partialY (X := X) k j
    exact ⟨D, dy, dx, fun A => derivative_span G D (fun a p q => dc (g a p q)) A.property.1⟩

/-- One allowed axis: after `h` independent column tests the remaining
kernel costs at most `number of generators / h + e` dimensions. -/
theorem generic_columns (g : I → X → Y → k) (h e : ℕ) (pos : 0 < h)
    (L : Submodule k (X → Y → k)) (row : Z → X → Y → k)
    (given : ∀ z, row z ∈ L ⊔ span k (Set.range g))
    (near : ∀ (U : Submodule k (X → k)) (J : Type) [Fintype J] (u : J → I),
      Function.Injective u →
      (∀ z, row z ∈ L ⊔ (span k (Set.range (g ∘ u)) ⊔ cylinders U ⊥)) →
      Fintype.card I ≤ Fintype.card J + finrank k U + e) :
    let F := JointField k (Fin h × Y) Empty
    let G := liftGenerators F g
    let y : Fin h → Y → F := fun t j => jointX k (t,j)
    finrank F (columnKernel (span F (Set.range G)) y) ≤ Fintype.card I / h + e := by
  intro F G y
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
  have price (U : Submodule F (X → F)) :
      finrank F (W ⊓ cylinders U ⊥ : Submodule F (X → Y → F)) ≤ finrank F U + e := by
    let m := finiteOrder ((Fin h × Y) ⊕ Empty)
    have hz : initialSpace m (⊥ : Submodule F (Y → F)) = ⊥ := by
      apply Submodule.finrank_eq_zero.mp
      rw [finrank_initialSpace, finrank_bot]
    refine (specialize_price m g U ⊥).trans ?_
    rw [hz, ← finrank_initialSpace m U]
    exact Joint.local_price g _ L row _ e given (near _)
  exact (finrank_columnKernel_le W y e price).trans (Nat.add_le_add
    ((Nat.le_div_iff_mul_le pos).mpr (cost.trans (finrank_range_le_card (R := F) G))) le_rfl)

private theorem infinite_joint (k A B : Type) [Field k] [Nonempty (A ⊕ B)] :
    Infinite (JointField k A B) :=
  Infinite.of_injective _ (IsFractionRing.injective (MvPolynomial (A ⊕ B) k) (JointField k A B))

/-- The corrected matrices span the whole annihilator. Even for finite
base fields the only comparisons of costs are in the original field. -/
theorem ground_corrections (g : I → X → Y → k) (e : ℕ)
    (L : Submodule k (X → Y → k)) (row : Z → X → Y → k)
    (given : ∀ z, row z ∈ L ⊔ span k (Set.range g))
    (near : ∀ (U : Submodule k (X → k)) (V : Submodule k (Y → k))
      (J : Type) [Fintype J] (u : J → I), Function.Injective u →
      (∀ z, row z ∈ L ⊔ (span k (Set.range (g ∘ u)) ⊔ cylinders U V)) →
      Fintype.card I ≤ Fintype.card J + (finrank k U + finrank k V) + e) :
    let F := JointField k X Y
    let W := span F (Set.range (liftGenerators F g))
    ∃ C : X × Y → Dual F (X → Y → F), span F (Set.range C) = W.dualAnnihilator ∧
      ∀ p, ∃ D : Matrix X Y F, D.rank ≤ 3 + 2 * e.sqrt ∧
        ∀ M, C p M = ∑ i, ∑ j, D i j * M i j := by
  intro F W
  cases isEmpty_or_nonempty (X ⊕ Y) with
  | inl empty =>
    have : IsEmpty X := ⟨fun x => empty.false (.inl x)⟩
    exact ⟨0, Subsingleton.elim _ _, fun p => isEmptyElim p.1⟩
  | inr nonempty =>
    have := infinite_joint k X Y
    obtain ⟨C,hC,rep⟩ := joint_corrections W (jointX k) (jointY k) e
      (generic_pair g e L row given near)
    refine ⟨C,hC,fun p => ?_⟩
    obtain ⟨_,_,D,hD,eq⟩ := rep p
    exact ⟨D,hD,fun M => (eq M).2⟩

/-- The one-sided test uses the specified `h` generic columns and a
single family of at most `card I / h + e` additional columns. -/
theorem ground_columns (g : I → X → Y → k) (h e : ℕ) (pos : 0 < h)
    (L : Submodule k (X → Y → k)) (row : Z → X → Y → k)
    (given : ∀ z, row z ∈ L ⊔ span k (Set.range g))
    (near : ∀ (U : Submodule k (X → k)) (J : Type) [Fintype J] (u : J → I),
      Function.Injective u →
      (∀ z, row z ∈ L ⊔ (span k (Set.range (g ∘ u)) ⊔ cylinders U ⊥)) →
      Fintype.card I ≤ Fintype.card J + finrank k U + e) :
    let F := JointField k (Fin h × Y) Empty
    let W := span F (Set.range (liftGenerators F g))
    let y : Fin h → Y → F := fun t j => jointX k (t,j)
    ∃ c : Fin (Fintype.card I / h + e) → Y → F, ∀ M ∈ W,
      columnEvaluation y M = 0 → columnEvaluation c M = 0 → M = 0 := by
  intro F W y
  cases isEmpty_or_nonempty Y with
  | inl empty => exact ⟨0, fun _ _ _ _ => Subsingleton.elim _ _⟩
  | inr nonempty =>
    have : Nonempty ((Fin h × Y) ⊕ Empty) := ⟨.inl (⟨0,pos⟩, nonempty.some)⟩
    have := infinite_joint k (Fin h × Y) Empty
    exact column_finish W y _ (generic_columns g h e pos L row given near)

#check ground_corrections
#print axioms ground_corrections
#check ground_columns
#print axioms ground_columns
#check generic_pair
#print axioms generic_pair
#check generic_columns
#print axioms generic_columns

end SliceCore.Block.JointKernel
