module

public import JointGenericRank
public import CliqueGeneric

@[expose] public section
noncomputable section
namespace SliceCore.Block.JointKernel
open Classical Module MvPolynomial
variable {k I J O : Type} [Field k] [Fintype I] [Fintype J] [Fintype O]

/-- Generic rank is attained over an infinite ground field, not just after extension. -/
theorem generic_max [Infinite k] (A : J → Matrix O I k) :
    IsGreatest (Set.range fun c : J → k => (evaluatePencil A c).rank) (genericRank A) := by
  refine ⟨?_, ?_⟩
  · let E := FractionRing (MvPolynomial J k)
    let M := (pencil A).map (algebraMap (MvPolynomial J k) E)
    obtain ⟨L,v,hv,sv,lv⟩ := exists_linearIndependent' E M.col
    let _ := Fintype.ofInjective v hv
    let D := M.submatrix id v
    have width : M.rank = Fintype.card L := by
      rw [M.rank_eq_finrank_span_cols, ← sv, finrank_span_eq_card lv]
    have dim : D.rank = Fintype.card L := by
      rw [D.rank_eq_finrank_span_cols]
      exact finrank_span_eq_card lv
    obtain ⟨S,u,hu,su,lu⟩ := exists_linearIndependent' E D.row
    let _ := Fintype.ofInjective u hu
    have height : D.rank = Fintype.card S := by
      rw [D.rank_eq_finrank_span_row, ← su, finrank_span_eq_card lu]
    let w := u ∘ Fintype.equivOfCardEq (dim.symm.trans height)
    have minor : (M.submatrix w v).det ≠ 0 := by
      rw [← Matrix.nonsingular_iff_det_ne_zero]
      exact Matrix.Nonsingular.of_linearIndependent_row (lu.comp _ (Equiv.injective _))
    by_contra bad
    apply minor
    unfold M
    rw [← RingHom.map_det_submatrix]
    suffices ((pencil A).submatrix w v).det = 0 by rw [this,map_zero]
    apply MvPolynomial.funext
    intro c
    rw [map_zero,RingHom.map_det_submatrix]
    have eq : (pencil A).map (eval c) = evaluatePencil A c := by
      ext x i
      simp [pencil,evaluatePencil]
    rw [eq]
    by_contra nz
    apply bad
    refine ⟨c,le_antisymm (rank_evaluate_le A c) ?_⟩
    change M.rank ≤ _
    rw [width, ← Matrix.rank_of_det_ne_zero nz]
    exact Matrix.rank_submatrix_le _ _ _
  · rintro _ ⟨c,rfl⟩
    exact rank_evaluate_le A c

/-- The pencil with one diagonal entry for each projective point has full
    generic rank but loses a coordinate at every ground-field assignment. -/
theorem finite_gap (k : Type) [Field k] [Fintype k] :
    ∃ A : Bool → Matrix (Option k) (Option k) k, genericRank A = Fintype.card k + 1 ∧
      ∀ c : Bool → k, (evaluatePencil A c).rank < genericRank A := by
  let u : Option k → k := fun i => i.elim 0 (fun _ => 1)
  let v : Option k → k := fun i => i.elim 1 (fun a => -a)
  let A : Bool → Matrix (Option k) (Option k) k := fun b => Matrix.diagonal (if b then v else u)
  let P : Option k → MvPolynomial Bool k := fun i => X false * C (u i) + X true * C (v i)
  have diag : pencil A = Matrix.diagonal P := by
    apply Matrix.ext
    intro i j
    by_cases eq : i = j <;> simp [pencil,A,Matrix.diagonal_apply,eq,P,add_comm]
  have nz (i) : P i ≠ 0 := by
    intro h
    cases i with
    | none =>
      have e := congrArg (eval (fun _ => (1 : k))) h
      simp [P,u,v] at e
    | some a =>
      have e := congrArg (eval (fun b => if b then (0 : k) else 1)) h
      simp [P,u,v] at e
  have full : genericRank A = Fintype.card k + 1 := by
    unfold genericRank
    rw [diag, ← Fintype.card_option]
    apply Matrix.rank_of_det_ne_zero
    let R := MvPolynomial Bool k
    let m := algebraMap R (FractionRing R)
    change (m.mapMatrix (Matrix.diagonal P)).det ≠ 0
    rw [← RingHom.map_det,Matrix.det_diagonal]
    intro h
    exact (Finset.prod_ne_zero_iff.mpr fun i _ => nz i)
      (IsFractionRing.injective R (FractionRing R) (h.trans (map_zero m).symm))
  refine ⟨A,full,fun c => ?_⟩
  rw [full, ← Fintype.card_option, ← Clique.fails_iff]
  let f : Option k → k := fun i => c false * u i + c true * v i
  have eq : evaluatePencil A c = Matrix.diagonal f := by
    ext i j
    by_cases e : i = j <;> simp [evaluatePencil,A,Matrix.diagonal_apply,e,f,add_comm]
  have hole : ∃ i, f i = 0 := by
    by_cases h : c true = 0
    · exact ⟨none,by simp [f,u,v,h]⟩
    refine ⟨some (c false / c true),?_⟩
    simp [f,u,v,mul_div_cancel₀ _ h]
  obtain ⟨i,hi⟩ := hole
  rw [eq]
  refine ⟨Pi.single i (1 : k),?_,?_⟩
  · intro e
    have h := congrFun e i
    simp at h
  funext j
  by_cases e : j = i <;> simp [Matrix.mulVec_diagonal,e,hi]

#check generic_max
#print axioms generic_max
#check finite_gap
#print axioms finite_gap
end SliceCore.Block.JointKernel
