module

public import JointLog
public import JointProfile
public import JointNecessity

@[expose] public section
noncomputable section
namespace SliceCore.Block
open Classical Module Submodule JointKernel

namespace JointKernel
variable {F X Y : Type} [Field F]

/-- On the same rectangle we retain the original dimension, detection by
initial rows and columns, and low-rank spanning tests of the annihilator. -/
def Low (W : Submodule F (X → Y → F)) (m s t : ℕ) : Prop :=
  ∃ (P : (X → F) →ₗ[F] (Fin m → F)) (Q : (Y → F) →ₗ[F] (Fin m → F)),
    let L := compressPair P Q
    Set.InjOn L W ∧ Detects (W.map L) (initial m s) (initial m t) ∧
    ∃ C : Fin m × Fin m → Dual F (Fin m → Fin m → F),
      span F (Set.range C) = (W.map L).dualAnnihilator ∧
      ∀ p, ∃ D : Matrix (Fin m) (Fin m) F, D.rank ≤ 1 + s + t ∧
        ∀ M, C p M = ∑ i, ∑ j, D i j * M i j

theorem low_iff [Fintype X] [Fintype Y] (W : Submodule F (X → Y → F)) (m s t : ℕ)
    (size : finrank F W ≤ m) : Low W m s t ↔ HasTests W s t := by
  constructor
  · rintro ⟨P,Q,inj,det,_⟩
    exact ⟨_,_,detects_of_compressPair W P Q _ _ inj det⟩
  · rintro ⟨r,c,h⟩
    obtain ⟨P,Q,sep⟩ := cross_witness W r c h size
    let L := compressPair P Q
    have det : Detects (W.map L) (initial m s) (initial m t) := by
      rintro _ ⟨M,hm,rfl⟩ hr hc
      rw [sep M hm (cross_zero _ hr hc), map_zero]
    refine ⟨P,Q,?_,det,detected_corrections _ _ _ det⟩
    intro M hm N hn eq
    apply sub_eq_zero.mp
    apply sep _ (W.sub_mem hm hn)
    change L M = L N at eq
    change sample _ (L (M - N)) = 0
    rw [map_sub, eq, sub_self, map_zero]
end JointKernel

namespace Rectangular.PairBounds
variable {A F I : Type} [Field F] [Fintype A] {X : A → Type} [∀ i, Fintype (X i)]
    {R : Set (Pattern A)} {p q : A} {G : I → X p → X q → F} [Fintype I] {e : ℕ}
    (H : PairBounds R p q G e)

include H in
theorem low_both (left : Allowed R p) (right : Allowed R q) (a b m : ℕ)
    (budget : e < (a+1)*(b+1)) (size : Fintype.card I ≤ m) :
    let K := JointField F (X p) (X q)
    Low (span K (Set.range (liftGenerators K G))) m (a+1) (b+1) := by
  intro K
  exact (low_iff _ _ _ _ ((finrank_range_le_card (R := K) (liftGenerators K G)).trans size)).mpr
    (H.both left right a b budget)

include H in
theorem low_first (left : Allowed R p) (m : ℕ) (size : Fintype.card I ≤ m) :
    let h := rounds (Fintype.card I) e
    let K := JointField F (Fin h × X q) Empty
    Low (span K (Set.range (liftGenerators K G))) m 0 (h+e) := by
  intro h K
  apply (low_iff _ _ _ _ ((finrank_range_le_card (R := K) (liftGenerators K G)).trans size)).mpr
  apply logarithmic_columns G e
  intro U
  simpa only [finrank_bot, Nat.add_zero] using H.price U ⊥ (.inr left) (.inl rfl)

#check Low
#print axioms low_iff
#check low_iff
#check low_both
#print axioms low_both
#check low_first
#print axioms low_first
end Rectangular.PairBounds
end SliceCore.Block
