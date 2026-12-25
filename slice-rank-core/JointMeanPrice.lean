module
public import JointTwoCuts
public import JointUniform

@[expose] public section
noncomputable section
namespace SliceCore.Block
open Classical Module Submodule
namespace JointKernel
variable {F V Z Y : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup Z] [Module F Z] [FiniteDimensional F Z]

/-- The strict uniform mean at positive slack requires the trivial common kernel. -/
theorem uniform_strict [AddCommGroup Y] [Module F Y] [Fintype Y]
    (T : Y →ₗ[F] (V →ₗ[F] Z)) (e : ℕ) (he : 0 < e) (price : Price T e)
    (joint : ∀ v, (∀ j, T j v = 0) → v = 0) :
    Fintype.card Y * finrank F V < 2 * (∑ y, finrank F (LinearMap.range (T y))) +
      Fintype.card Y * e := by
  let K := fun y => LinearMap.ker (T y)
  let L := fun y => LinearMap.range (T y)
  have avg := average_bound K L (fun v h => joint v (fun y => LinearMap.mem_ker.mp (h y))) e (by
    intro N i U B hu _ hb tie
    apply price U B
    intro j
    apply carry_best K L N i U B hu hb tie (T j) (Equiv.addRight j)
    rintro y _ ⟨v,hv,rfl⟩
    refine ⟨v,?_⟩
    change T (y+j) v = T j v
    rw [map_add,LinearMap.add_apply,LinearMap.mem_ker.mp hv,zero_add])
  rw [ite_eq_right he.ne'] at avg
  have total : (∑ y, (finrank F (L y) + finrank F (K y))) = Fintype.card Y * finrank F V := by
    simp only [L,K,LinearMap.finrank_range_add_finrank_ker,Finset.sum_const,
      Finset.card_univ,smul_eq_mul]
  rw [Finset.sum_add_distrib] at total
  change _ < 2 * (∑ y, finrank F (L y)) + _
  omega

variable {X : Type} [Fintype X] [Fintype Y]

def columnFamily (W : Submodule F (X → Y → F)) (y : Y) : W →ₗ[F] (X → F) :=
  (colOutput (LinearMap.proj y)).comp W.subtype

theorem column_price_iff (W : Submodule F (X → Y → F)) (e : ℕ) :
    Price (columnFamily W) e ↔ ∀ B : Submodule F (X → F),
      finrank F (W ⊓ cylinders B ⊥ : Submodule F (X → Y → F)) ≤ finrank F B + e := by
  constructor
  · intro price B
    let U := (cylinders B (⊥ : Submodule F (Y → F))).comap W.subtype
    have eq : U.map W.subtype = W ⊓ cylinders B ⊥ := by
      rw [show U = _ from rfl, Submodule.map_comap_eq, range_subtype, inf_comm]
    rw [← eq,finrank_map_subtype_eq]
    apply price U B
    rintro y _ ⟨M,hM,rfl⟩
    obtain ⟨A,hA,C,hC,h⟩ := Submodule.mem_sup.mp (show M.val ∈ cylinders B ⊥ from hM)
    have zero : C = 0 := funext fun x => ((mem_iInf _).mp hC x : C x = 0)
    rw [zero,add_zero] at h
    change (fun x => M.val x y) ∈ B
    rw [← h]
    exact (mem_iInf _).mp hA y
  · intro price U B sub
    rw [← Submodule.finrank_map_subtype_eq W U]
    refine le_trans (Submodule.finrank_mono ?_) (price B)
    rintro _ ⟨M,hM,rfl⟩
    refine ⟨M.property,mem_sup_left ((mem_iInf _).mpr fun y => ?_)⟩
    exact sub y ⟨M,hM,rfl⟩

#check uniform_strict
#print axioms uniform_strict
#check column_price_iff
#print axioms column_price_iff
end JointKernel

namespace Rectangular.TwoCuts
open JointKernel

theorem operator_price_iff {F : Type} [Field F] {X : Fin 3 → Type} [∀ i, Fintype (X i)]
    (base : ∀ i, X i) (g : X 2 → X 0 → X 1 → F) (e : ℕ) :
    let W := span F (Set.range g)
    finrank F W ≤ rank available (table (X := X) g) + e ↔ Price (columnFamily W) e := by
  intro W
  exact (price_iff base g e).trans (column_price_iff W e).symm

#check operator_price_iff
#print axioms operator_price_iff
end Rectangular.TwoCuts
end SliceCore.Block
