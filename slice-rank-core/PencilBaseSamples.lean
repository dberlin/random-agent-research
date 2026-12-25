module

public import JointGenericRank
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
import all JointGenericRank

@[expose] public section
noncomputable section
namespace SliceCore.Block.JointKernel
open Classical Module Submodule

variable {k F X I J : Type} [Field k] [Field F] [Fintype I] [Fintype X] [Fintype J]

private theorem rank_pencil_embedding (A : J → Matrix X I k)
    (f : MvPolynomial J k →+* F) (hf : Function.Injective f) :
    ((pencil A).map f).rank = genericRank A := by
  let L := FractionRing (MvPolynomial J k)
  let g : L →+* F := IsFractionRing.lift hf
  unfold genericRank
  rw [← Paired.rank_extension g]
  congr 1
  ext x i
  exact (IsFractionRing.lift_algebraMap hf (K := L) _).symm

/-- Generic rank itself is invariant under arbitrary field extensions. -/
theorem genericRank_extension (A : J → Matrix X I k) (f : k →+* F) :
    genericRank (fun j => (A j).map f) = genericRank A := by
  let R := MvPolynomial J F
  let g := (algebraMap R (FractionRing R)).comp (MvPolynomial.map f : MvPolynomial J k →+* R)
  have hg : Function.Injective g := (IsFractionRing.injective R (FractionRing R)).comp
    (MvPolynomial.map_injective f f.injective)
  rw [← rank_pencil_embedding A g hg]
  unfold genericRank
  congr 1
  ext x i
  simp [pencil, g, R]

/-- Every algebraically independent coefficient tuple realizes generic rank. -/
theorem rank_evaluate_eq [Algebra k F] (A : J → Matrix X I k) (c : J → F)
    (hc : AlgebraicIndependent k c) : (evaluatePencil A c).rank = genericRank A := by
  let f := (MvPolynomial.aeval c : MvPolynomial J k →ₐ[k] F).toRingHom
  rw [← rank_pencil_embedding A f hc]
  congr 1
  ext x i
  simp [evaluatePencil, pencil, f]

local notation "E" => JointField k (J × J) Empty

/-- The rank identity for each sample, all in the same joint field. -/
theorem generic_sample_rank (A : J → Matrix X I k) (i : J) :
    (evaluatePencil A (fun j => (jointX k (j,i) : E))).rank = genericRank A := by
  apply rank_evaluate_eq
  let R := MvPolynomial ((J × J) ⊕ Empty) k
  let f := IsScalarTower.toAlgHom k R E
  exact ((MvPolynomial.algebraicIndependent_X ((J × J) ⊕ Empty) k).map' (f := f)
    (IsFractionRing.injective R E)).comp (fun j => Sum.inl (j,i)) (by
      intro a b h
      exact (Prod.mk.inj (Sum.inl.inj h)).1)

omit [Fintype X] [Fintype I] in
/-- The generic combinations span exactly the extended matrix space, even
when the original list of generators is redundant. -/
theorem generic_sample_span (A : J → Matrix X I k) :
    span E (Set.range fun i => evaluatePencil A (fun j => (jointX k (j,i) : E))) =
      span E (Set.range fun j => (A j).map (algebraMap k E)) := by
  let C : Matrix J J E := Matrix.of fun j i => jointX k (j,i)
  apply le_antisymm <;> apply span_le.mpr
  · rintro _ ⟨i,rfl⟩
    refine (mem_span_range_iff_exists_fun _).mpr ⟨C.col i, ?_⟩
    ext x t
    simp [Matrix.sum_apply, C, evaluatePencil]
  · rintro _ ⟨j,rfl⟩
    have onto : Function.Surjective C.mulVec := variable_basis
    obtain ⟨a,ha⟩ := onto (fun l => if l = j then 1 else 0)
    refine (mem_span_range_iff_exists_fun _).mpr ⟨a, ?_⟩
    ext x t
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, evaluatePencil,
      Matrix.of_apply, Matrix.map_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    have step (l : J) : (∑ i, a i * ((jointX k (l,i) : E) * algebraMap k E (A l x t))) =
        (if l = j then 1 else 0) * algebraMap k E (A l x t) := by
      rw [← show (∑ i, C l i * a i) = _ from congrFun ha l, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      change a i * (C l i * _) = _
      ac_rfl
    simp_rw [step]
    simp [ite_mul]

#check genericRank_extension
#print axioms genericRank_extension
#check rank_evaluate_eq
#print axioms rank_evaluate_eq
#check generic_sample_rank
#print axioms generic_sample_rank
#check generic_sample_span
#print axioms generic_sample_span
end SliceCore.Block.JointKernel
