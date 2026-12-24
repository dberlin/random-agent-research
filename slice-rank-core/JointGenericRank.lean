module

public import JointPencil

@[expose] public section
noncomputable section
namespace SliceCore.Block.JointKernel
open Classical Module Submodule

variable {k X I J : Type} [Field k] [Fintype I] [Fintype X] [Fintype J]
local notation "E" => JointField k (J × J) Empty

/-- The columns of the variable coefficient matrix span: the identity is
one specialization with nonzero determinant. -/
private theorem variable_basis : Function.Surjective
    (Matrix.of fun j i : J => (jointX k (j,i) : E)).mulVec := by
  let R := MvPolynomial ((J × J) ⊕ Empty) k
  let f := algebraMap R E
  let P : Matrix J J R := Matrix.of fun j i => MvPolynomial.X (Sum.inl (j,i))
  let u : ((J × J) ⊕ Empty) → k := Sum.elim (fun p => (1 : Matrix J J k) p.1 p.2) Empty.elim
  let g : R →+* k := MvPolynomial.eval u
  have id : g.mapMatrix P = 1 := by
    ext j i
    change g (MvPolynomial.X (Sum.inl (j,i))) = _
    rw [show g = MvPolynomial.eval u from rfl, MvPolynomial.eval_X]
    rfl
  have nz : P.det ≠ 0 := by
    intro h
    have eq := g.map_det P
    rw [h, map_zero, id, Matrix.det_one] at eq
    exact zero_ne_one eq
  change Function.Surjective (f.mapMatrix P).mulVec
  rw [Matrix.mulVec_surjective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det,
    isUnit_iff_ne_zero]
  exact fun h => nz (IsFractionRing.injective R E (h.trans (map_zero _).symm))

omit [Fintype X] in
private theorem basis_price {F : Type} [Field F] [Algebra k F] (A : J → Matrix X I k)
    (C : Matrix J J F) (onto : Function.Surjective C.mulVec) (e : ℕ)
    (price : Price (fun j => ((A j).map (algebraMap k F)).mulVecLin) e) :
    Price (fun j => (evaluatePencil A (C.col j)).mulVecLin) e := by
  intro U B sub
  apply price U B
  rintro j _ ⟨v, hv, rfl⟩
  obtain ⟨a, ha⟩ := onto (fun l => if l = j then 1 else 0)
  have mem : (∑ i, a i • (evaluatePencil A (C.col i)).mulVecLin v) ∈ B :=
    B.sum_mem fun i _ => B.smul_mem _ (sub i ⟨v, hv, rfl⟩)
  convert mem using 1
  funext x
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, evaluatePencil, Matrix.of_apply,
    Matrix.col_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := J)) (t := Finset.univ (α := I))]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm]
  have step (l : J) : (∑ i, a i * (C l i * algebraMap k F (A l x t) * v t)) =
      (if l = j then 1 else 0) * algebraMap k F (A l x t) * v t := by
    rw [← show (∑ i, C l i * a i) = _ from congrFun ha l, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ac_rfl
  simp_rw [step]
  simp [ite_mul]

attribute [local instance 2000] Ring.toIntAlgebra

omit [Fintype X] in
/-- Differentiating the kernel equation in direction `c` works in every
characteristic. Only the coordinates of one sample need to be varied. -/
private theorem pencil_tangent (A : J → Matrix X I k) (i : J) (c : J → E) :
    let M := evaluatePencil A (fun j => (jointX k (j,i) : E))
    (LinearMap.ker M.mulVecLin).map (evaluatePencil A c).mulVecLin ≤
      LinearMap.range M.mulVecLin := by
  intro M
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨D, dx, _, dc⟩ := exists_joint_derivation (X := J × J) (Y := Empty) k
    (fun p => c p.1) (fun _ => 0)
  have dm (x : X) (t : I) : D (M x t) = evaluatePencil A c x t := by
    simp only [M, evaluatePencil, Matrix.of_apply, map_sum, D.leibniz, dc, dx,
      smul_eq_mul, zero_mul, zero_add, mul_comm]
  refine ⟨-(fun t => D (v t)), ?_⟩
  rw [map_neg]
  funext x
  have h := congrArg D (congrFun (LinearMap.mem_ker.mp hv) x)
  change D (∑ t, M x t * v t) = D 0 at h
  simp only [map_sum, D.leibniz, dm, smul_eq_mul, Finset.sum_add_distrib, map_zero] at h
  change -(∑ t, M x t * D (v t)) = ∑ t, evaluatePencil A c x t * v t
  rw [neg_eq_iff_add_eq_zero]
  simpa only [mul_comm, add_comm] using h

/-- The dimension-dependent noncommutative to generic rank comparison.
No field-size, independence, square shape or full-support hypothesis. -/
theorem generic_rank_ratio (A : J → Matrix X I k) :
    (Fintype.card J + 1) * ncRank (fun j => (A j).mulVecLin) ≤
      2 * Fintype.card J * genericRank A := by
  let C : Matrix J J E := Matrix.of fun j i => jointX k (j,i)
  let T := fun i => (evaluatePencil A (C.col i)).mulVecLin
  let e := finrank k (I → k) - ncRank (fun j => (A j).mulVecLin)
  have price : Price T e := basis_price A C variable_basis e
    (pencil_price (finiteOrder ((J × J) ⊕ Empty)) A e (ncRank_price _))
  have cmp := extra_sample T e price (fun i j => pencil_tangent A i (C.col j))
  have upper : (∑ i, finrank E (LinearMap.range (T i))) ≤ Fintype.card J * genericRank A := by
    calc
      _ ≤ ∑ _i : J, genericRank A := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact rank_evaluate_le A (C.col i)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have size : finrank E (I → E) = finrank k (I → k) := by simp
  rw [size] at cmp
  rw [mul_assoc]
  have le : ncRank (fun j => (A j).mulVecLin) ≤ finrank k (I → k) :=
    (ncRank_min _).2 ⟨⊥, ⊥, fun _ => by simp, by simp⟩
  unfold e at cmp
  rw [Nat.sub_sub_self le] at cmp
  exact cmp.trans (Nat.mul_le_mul_left _ upper)

#check generic_rank_ratio
#print axioms generic_rank_ratio
end SliceCore.Block.JointKernel
