module

public import JointOne
public import JointDescent
public import Envelope
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

@[expose] public section
noncomputable section
namespace SliceCore.Block.SlackInterior
open Classical Module Submodule JointKernel

variable {K F X Y Z I σ : Type} [Field K] [Field F] [Algebra K F] {m : ℕ}

/-- Extend the whole matrix space, allowing new coefficients on the old generators. -/
def extendMatrices (F : Type) [Field F] [Algebra K F] (W : Submodule K (X → Y → K)) :=
  span F (Set.range (liftGenerators F (fun M : W => M.val)))

theorem extendMatrices_span (g : I → X → Y → K) :
    extendMatrices F (span K (Set.range g)) = span F (Set.range (liftGenerators F g)) := by
  let L : (X → Y → K) →ₗ[K] (X → Y → F) := {
    toFun A x y := algebraMap K F (A x y)
    map_add' A B := by ext; simp
    map_smul' c A := by ext; simp [Algebra.smul_def] }
  let U := span F (Set.range (liftGenerators F g))
  have le : span K (Set.range g) ≤ (U.restrictScalars K).comap L := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact subset_span (s := Set.range (liftGenerators F g)) ⟨i,rfl⟩
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨A,rfl⟩
    exact le A.property
  · apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact subset_span ⟨⟨g i,subset_span ⟨i,rfl⟩⟩,rfl⟩

private theorem basis_span [Fintype X] [Fintype Y] (W : Submodule K (X → Y → K)) :
    span K (Set.range (fun i => (finBasis K W i).val)) = W := by
  change span K (Set.range (W.subtype ∘ finBasis K W)) = W
  rw [Set.range_comp, ← map_span, Basis.span_eq, Submodule.map_top, range_subtype]

private theorem span_rank [Fintype I] (g : I → X → Y → K) :
    finrank K (span K (Set.range g)) =
      (Matrix.of fun p : X × Y => fun i => g i p.1 p.2).rank := by
  rw [← (LinearEquiv.curry K K X Y).symm.finrank_map_eq, map_span,
    ← Set.range_comp, Matrix.rank_eq_finrank_span_cols]
  rfl

variable [Fintype X] [Fintype Y]

theorem finrank_extendMatrices (F : Type) [Field F] [Algebra K F]
    (W : Submodule K (X → Y → K)) : finrank F (extendMatrices F W) = finrank K W := by
  rw [← basis_span W, extendMatrices_span, span_rank, span_rank]
  exact Paired.rank_extension (algebraMap K F) _

/-- Choose independent entries of the space. Each chosen entry gets its own
output slot, even if several entries use the same complementary coordinate.
Unused slots are zero; in particular an empty axis needs no default letter. -/
theorem coordinate_compression (W : Submodule K (X → Y → K)) (size : finrank K W ≤ m) :
    ∃ a : Fin m → Y → K, (∀ t, a t = 0 ∨ ∃ y, ∀ j, a t j = if y = j then 1 else 0) ∧
      Set.InjOn (columnEvaluation a) (W : Set (X → Y → K)) := by
  let g i := (finBasis K W i).val
  let A := Matrix.of fun p : X × Y => fun i => g i p.1 p.2
  obtain ⟨J,r,hr,sr,lr⟩ := exists_linearIndependent' K A.row
  let _ := Fintype.ofInjective r hr
  have dim : finrank K W = Fintype.card J := by
    calc
      _ = A.rank := (congrArg (fun U : Submodule K (X → Y → K) => finrank K U)
        (basis_span W).symm).trans (span_rank g)
      _ = _ := by rw [A.rank_eq_finrank_span_row, ← sr, finrank_span_eq_card lr]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card J ≤ Fintype.card (Fin m) by rw [← dim, Fintype.card_fin]; exact size)
  let row (j : J) (y : Y) : K := if (r j).2 = y then 1 else 0
  let a : Fin m → Y → K := Function.extend e row 0
  have hit (j : J) : a (e j) = row j := e.injective.extend_apply row 0 j
  refine ⟨a,?_,LinearMap.disjoint_ker_iff_injOn.mp (disjoint_ker_of_finrank_le _ ?_)⟩
  · intro t
    by_cases h : ∃ j, e j = t
    · obtain ⟨j,rfl⟩ := h
      exact .inr ⟨(r j).2,fun y => congrFun (hit j) y⟩
    exact .inl (Function.extend_apply' _ _ _ h)
  let B := Matrix.of fun p : Fin m × X => fun i => columnEvaluation a (g i) p.1 p.2
  have eq : B.submatrix (fun j => (e j,(r j).1)) id = A.submatrix r id := by
    ext j i
    change (∑ y, a (e j) y * g i (r j).1 y) = g i (r j).1 (r j).2
    simp [hit,row,ite_mul]
  have full : (A.submatrix r id).rank = Fintype.card J := by
    rw [Matrix.rank_eq_finrank_span_row]
    exact finrank_span_eq_card lr
  have image : finrank K (W.map (columnEvaluation a)) = B.rank := by
    conv_lhs => rw [← basis_span W, map_span, ← Set.range_comp, span_rank]
    rfl
  rw [image]
  conv_lhs => rw [dim, ← full, ← eq]
  exact Matrix.rank_submatrix_le _ _ _

/-- Every nonzero minor obtained by specializing the tests over `K`
survives at algebraically independent matrix entries over `K`. -/
theorem compression_rank_le (W : Submodule K (X → Y → K)) (b : Fin m → Y → K)
    (a : Fin m → Y → F) (fresh : AlgebraicIndependent K (Function.uncurry a)) :
    finrank K (W.map (columnEvaluation b)) ≤
      finrank F ((extendMatrices F W).map (columnEvaluation a)) := by
  let g i := (finBasis K W i).val
  let P : Matrix (Fin m × X) (Fin (finrank K W)) (MvPolynomial (Fin m × Y) K) :=
    Matrix.of fun p i => ∑ y, MvPolynomial.X (p.1,y) * MvPolynomial.C (g i p.2 y)
  let u := MvPolynomial.eval (Function.uncurry b)
  let v : MvPolynomial (Fin m × Y) K →+* F := (MvPolynomial.aeval (Function.uncurry a)).toRingHom
  have left : finrank K (W.map (columnEvaluation b)) = (P.map u).rank := by
    conv_lhs => rw [← basis_span W, map_span, ← Set.range_comp, span_rank]
    congr 1
    ext p i
    change (∑ y, b p.1 y * g i p.2 y) = u (P p i)
    simp [P,u]
  have right : finrank F ((extendMatrices F W).map (columnEvaluation a)) = (P.map v).rank := by
    conv_lhs => rw [← basis_span W, extendMatrices_span, map_span, ← Set.range_comp, span_rank]
    congr 1
    ext p i
    change (∑ y, a p.1 y * algebraMap K F (g i p.2 y)) = v (P p i)
    simp [P,v]
  rw [left,right]
  apply Paired.rank_le_of_minors
  intro L _ _ r c nonzero
  rw [← RingHom.map_det_submatrix] at nonzero ⊢
  intro zero
  have h := fresh.eq_zero_of_aeval_eq_zero _ zero
  exact nonzero (by rw [h, map_zero])

/-- One allowed low axis. Use the same `m` forms on every `X`-slice;
injectivity holds even for combinations over the larger field. -/
theorem generic_compression (W : Submodule K (X → Y → K)) (size : finrank K W ≤ m)
    (a : Fin m → Y → F) (fresh : AlgebraicIndependent K (Function.uncurry a)) :
    Set.InjOn (columnEvaluation a) (extendMatrices F W : Set (X → Y → F)) := by
  obtain ⟨b,_,inj⟩ := coordinate_compression W size
  apply LinearMap.disjoint_ker_iff_injOn.mp
  apply disjoint_ker_of_finrank_le
  rw [finrank_extendMatrices]
  refine le_trans ?_ (compression_rank_le W b a fresh)
  rw [← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj
    (LinearMap.injective_domRestrict_iff.mpr (LinearMap.disjoint_ker_iff_injOn.mpr inj))]

/-- Direct generator formulation: no independence of the supplied list is needed. -/
theorem generic_compression_span (g : I → X → Y → K)
    (size : finrank K (span K (Set.range g)) ≤ m)
    (a : Fin m → Y → F) (fresh : AlgebraicIndependent K (Function.uncurry a)) :
    Set.InjOn (columnEvaluation a) (span F (Set.range (liftGenerators F g)) : Set (X → Y → F)) := by
  rw [← extendMatrices_span]
  exact generic_compression _ size a fresh

omit [Fintype X] in
/-- Raw compression commutes with any linear quotient on the untouched axis. -/
theorem compression_commutes (Q : (X → K) →ₗ[K] (Z → K)) (a : Fin m → Y → K)
    (M : X → Y → K) (t : Fin m) :
    Q (columnEvaluation a M t) =
      columnEvaluation a (fun z y => Q (fun x => M x y) z) t := by
  have eq : columnEvaluation a M t = ∑ y, a t y • (fun x => M x y) := by
    funext x
    simp [columnEvaluation,Finset.sum_apply]
  rw [eq,map_sum]
  funext z
  simp [columnEvaluation,Finset.sum_apply]

/-- Neither axis allowed: the untouched axis is `Unit`, so every
output is a single scalar test on the full interior. -/
theorem generic_linear (W : Submodule K (Y → K)) (size : finrank K W ≤ m)
    (a : Fin m → Y → F) (fresh : AlgebraicIndependent K (Function.uncurry a)) :
    Set.InjOn (Matrix.of a).mulVecLin (extendSpace (algebraMap K F) W : Set (Y → F)) := by
  let L (k : Type) [Field k] : (Y → k) →ₗ[k] (Unit → Y → k) :=
    LinearMap.pi fun _ => LinearMap.id
  have inj := generic_compression (W.map (L K)) ((finrank_map_le _ _).trans size) a fresh
  have sub : (extendSpace (algebraMap K F) W).map (L F) ≤ extendMatrices F (W.map (L K)) := by
    rw [extendSpace,map_span]
    apply span_le.mpr
    rintro _ ⟨_,⟨w,rfl⟩,rfl⟩
    exact subset_span ⟨⟨L K w.val,mem_map_of_mem w.property⟩,rfl⟩
  intro u hu v hv h
  have eq : columnEvaluation a (L F u) = columnEvaluation a (L F v) :=
    funext fun t => funext fun _ => congrFun h t
  exact congrFun (inj (sub (mem_map_of_mem hu)) (sub (mem_map_of_mem hv)) eq) ()

local notation "E" => FractionRing (MvPolynomial σ K)

/-- Use any block of fresh variables in a common parameter type. -/
def indeterminateRows (K : Type) [Field K] (e : (Fin m × Y) ↪ σ) :
    Fin m → Y → FractionRing (MvPolynomial σ K) :=
  fun t y => algebraMap (MvPolynomial σ K) _ (MvPolynomial.X (e (t,y)))

omit [Fintype Y] in
theorem indeterminateRows_fresh (K : Type) [Field K] (e : (Fin m × Y) ↪ σ) :
    AlgebraicIndependent K (Function.uncurry (indeterminateRows K e)) := by
  let R := MvPolynomial σ K
  let f := IsScalarTower.toAlgHom K R (FractionRing R)
  exact ((MvPolynomial.algebraicIndependent_X σ K).map' (f := f)
    (IsFractionRing.injective R (FractionRing R))).comp e e.injective

theorem indeterminate_compression (W : Submodule K (X → Y → K)) (size : finrank K W ≤ m)
    (e : (Fin m × Y) ↪ σ) :
    Set.InjOn (columnEvaluation (indeterminateRows K e)) (extendMatrices E W : Set (X → Y → E)) :=
  generic_compression W size _ (indeterminateRows_fresh K e)

theorem indeterminate_linear (W : Submodule K (Y → K)) (size : finrank K W ≤ m)
    (e : (Fin m × Y) ↪ σ) :
    Set.InjOn (Matrix.of (indeterminateRows K e)).mulVecLin
      (extendSpace (algebraMap K E) W : Set (Y → E)) :=
  generic_linear W size _ (indeterminateRows_fresh K e)

#check extendMatrices_span
#print axioms extendMatrices_span
#check finrank_extendMatrices
#print axioms finrank_extendMatrices
#check coordinate_compression
#print axioms coordinate_compression
#check compression_rank_le
#print axioms compression_rank_le
#check generic_compression_span
#print axioms generic_compression_span
#check compression_commutes
#print axioms compression_commutes
#check indeterminateRows_fresh
#print axioms indeterminateRows_fresh
#check generic_compression
#print axioms generic_compression
#check generic_linear
#print axioms generic_linear
#check indeterminate_compression
#print axioms indeterminate_compression
#check indeterminate_linear
#print axioms indeterminate_linear
end SliceCore.Block.SlackInterior
