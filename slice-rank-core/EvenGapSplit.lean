module
public import JointGenericRank
public import YangRank
@[expose] public section
noncomputable section
namespace SliceCore.Block.JointKernel.EvenGap
open Classical Module Submodule
variable {k X I J : Type} [Field k] [Fintype I] [Fintype X] [Fintype J]

abbrev cost (A : J → Matrix X I k) := ncRank fun j => (A j).mulVecLin

def Sharp (A : J → Matrix X I k) : Prop :=
  (Fintype.card J + 1) * cost A = 2 * Fintype.card J * genericRank A

omit [Fintype J] in
theorem block_price (A : J → Matrix X I k) (P : Matrix I I k) (Q : Matrix X X k)
    (U : Submodule k (I → k)) (B : Submodule k (X → k))
    (hp : P.mulVecLin.range = U) (hq : Q.mulVecLin.ker = B) :
    cost A + finrank k U ≤ cost (fun j => A j * P) + finrank k (I → k) ∧
    cost A ≤ cost (fun j => Q * A j) + finrank k B := by
  constructor
  · obtain ⟨W,C,sub,val⟩ := (ncRank_min fun j => (A j * P).mulVecLin).1
    have h : cost A ≤ finrank k (I → k) - finrank k (W.map P.mulVecLin) + finrank k C := by
      apply (ncRank_min _).2
      refine ⟨_, C, ?_, rfl⟩
      intro j
      rw [← Submodule.map_comp, ← Matrix.mulVecLin_mul]
      exact sub j
    have t := P.mulVecLin.finrank_range_add_finrank_ker
    rw [hp] at t
    have := Yang.map_dimension P.mulVecLin W
    have := finrank_mono (inf_le_right : W ⊓ P.mulVecLin.ker ≤ P.mulVecLin.ker)
    change _ = cost (fun j => A j * P) at val
    omega
  · obtain ⟨W,C,sub,val⟩ := (ncRank_min fun j => (Q * A j).mulVecLin).1
    have h : cost A ≤ finrank k (I → k) - finrank k W + finrank k (C.comap Q.mulVecLin) := by
      apply (ncRank_min _).2
      refine ⟨W, _, ?_, rfl⟩
      intro j
      rw [← map_le_iff_le_comap, ← Submodule.map_comp, ← Matrix.mulVecLin_mul]
      exact sub j
    have d := Yang.map_dimension Q.mulVecLin (C.comap Q.mulVecLin)
    rw [hq] at d
    have := finrank_mono (inf_le_right : C.comap Q.mulVecLin ⊓ B ≤ B)
    have := finrank_mono (map_comap_le Q.mulVecLin C)
    change _ = cost (fun j => Q * A j) at val
    omega

local notation "E" => FractionRing (MvPolynomial J k)
private def liftPencil (A : J → Matrix X I k) : Matrix X I E :=
  ∑ j, (algebraMap (MvPolynomial J k) E (MvPolynomial.X j)) • (A j).map (algebraMap k E)

omit [Fintype X] in
private theorem lift_rank (A : J → Matrix X I k) : genericRank A = (liftPencil A).rank := by
  unfold genericRank
  congr 1
  ext x i
  simp only [liftPencil, pencil, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
    Matrix.of_apply, map_sum, map_mul, smul_eq_mul, IsScalarTower.algebraMap_apply k (MvPolynomial J k) E,
    MvPolynomial.algebraMap_eq]

/-- Generic rank dominates the sum of the diagonal generic ranks, computed
in the same rational function field. -/
theorem block_rank (A : J → Matrix X I k) (P : Matrix I I k) (Q : Matrix X X k)
    (zero : ∀ j, Q * A j * P = 0) :
    genericRank (fun j => A j * P) + genericRank (fun j => Q * A j) ≤ genericRank A := by
  let R := P.map (algebraMap k E)
  let S := Q.map (algebraMap k E)
  let M := liftPencil A
  have left : liftPencil (fun j => A j * P) = M * R := by
    unfold M R liftPencil
    rw [Matrix.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [Matrix.smul_mul, Matrix.map_mul]
  have right : liftPencil (fun j => Q * A j) = S * M := by
    unfold M S liftPencil
    rw [Matrix.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Matrix.mul_smul, Matrix.map_mul]
  have vanish : S * M * R = 0 := by
    rw [← right]
    unfold R liftPencil
    rw [Matrix.sum_mul]
    apply Finset.sum_eq_zero
    intro j _
    rw [Matrix.smul_mul, ← Matrix.map_mul, zero, Matrix.map_zero _ (map_zero _), smul_zero]
  have sub : (M * R).mulVecLin.range ≤ M.mulVecLin.range ⊓ S.mulVecLin.ker := by
    refine le_inf ?_ ?_
    · rw [Matrix.mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _
    · rw [LinearMap.range_le_ker_iff, ← Matrix.mulVecLin_mul, ← Matrix.mul_assoc, vanish,
        Matrix.mulVecLin_zero]
  have d := Yang.map_dimension S.mulVecLin M.mulVecLin.range
  rw [← LinearMap.range_comp, ← Matrix.mulVecLin_mul] at d
  rw [lift_rank, lift_rank, lift_rank, left, right]
  exact (Nat.add_le_add_right (finrank_mono sub) _).trans (by rw [add_comm]; exact d.le)

/-- A proper intermediate tight compression yields a smaller positive equality
example by projecting the output. The input and output index types do not change. -/
theorem smaller (A : J → Matrix X I k) (sharp : Sharp A)
    (U : Submodule k (I → k)) (B : Submodule k (X → k))
    (sub : ∀ j, U.map (A j).mulVecLin ≤ B)
    (tight : cost A + finrank k U = finrank k (I → k) + finrank k B)
    (pos : 0 < finrank k B) (proper : finrank k U < finrank k (I → k)) :
    ∃ D : J → Matrix X I k, Sharp D ∧ 0 < cost D ∧ cost D < cost A := by
  obtain ⟨L,hL⟩ := U.exists_isCompl
  obtain ⟨H,hH⟩ := B.exists_isCompl
  let P := LinearMap.toMatrix' (U.projection L hL)
  let Q := LinearMap.toMatrix' (H.projection B hH.symm)
  have hp : P.mulVecLin.range = U := by
    change (Matrix.toLin' P).range = U
    rw [show P = _ from rfl, Matrix.toLin'_toMatrix', range_projection]
  have hq : Q.mulVecLin.ker = B := by
    change (Matrix.toLin' Q).ker = B
    rw [show Q = _ from rfl, Matrix.toLin'_toMatrix', ker_projection]
  have kill (j : J) : U.map (Q * A j).mulVecLin ≤ ⊥ := by
    rw [Matrix.mulVecLin_mul, Submodule.map_comp, map_le_iff_le_comap]
    exact (sub j).trans hq.ge
  have zero (j : J) : Q * A j * P = 0 := by
    apply Matrix.toLin'.injective
    rw [map_zero]
    change (Q * A j * P).mulVecLin = 0
    rw [← LinearMap.range_eq_bot, Matrix.mulVecLin_mul, LinearMap.range_comp, hp]
    exact le_bot_iff.mp (kill j)
  let C := fun j => A j * P
  let D := fun j => Q * A j
  have h : cost D ≤ finrank k (I → k) - finrank k U + finrank k (⊥ : Submodule k (X → k)) :=
    (ncRank_min _).2 ⟨U,⊥,kill,rfl⟩
  rw [finrank_bot] at h
  obtain ⟨a,b⟩ := block_price A P Q U B hp hq
  change cost A + finrank k U ≤ cost C + _ at a
  change cost A ≤ cost D + _ at b
  refine ⟨D,?_,by omega,by omega⟩
  have sum : cost A ≤ cost C + cost D := by omega
  have g := Nat.mul_le_mul_left (Fintype.card J + 1) sum
  have r := Nat.mul_le_mul_left (2 * Fintype.card J) (block_rank A P Q zero)
  rw [Nat.mul_add] at g r
  have c : (Fintype.card J + 1) * cost C ≤ 2 * Fintype.card J * genericRank C := generic_rank_ratio C
  change 2 * Fintype.card J * genericRank C + 2 * Fintype.card J * genericRank D ≤ _ at r
  exact le_antisymm (generic_rank_ratio D) (by unfold Sharp at sharp; omega)

#check smaller
#print axioms smaller
end SliceCore.Block.JointKernel.EvenGap
