module

public import CrossBasis

@[expose] public section
noncomputable section
namespace SliceCore.Corner.Cross
open Classical Module MvPolynomial Block Block.TensorBasis Block.Band.Geometry
variable {F J K D : Type} [Field F] {m n p q : ℕ}

/-- Passing from a list of rows to its image loses no rank, even when some
entries occur more than once. -/
private theorem maximal_rows [Fintype K] [Fintype D] {T : K → Grid m n p → F}
    {x : Params m n p → F} (best : MaximalTests (polyRows T) x)
    (a : D → Key m n p) (y : Params m n p → F) :
    (((polyRows T).map (eval y)).submatrix a id).rank ≤
      (((polyRows T).map (eval x)).submatrix a id).rank := by
  let s := Finset.univ.image a
  let u : D → ↥s := fun i => ⟨a i,Finset.mem_image_of_mem a (Finset.mem_univ _)⟩
  have onto (i : ↥s) : ∃ j, a j = i.val := by
    obtain ⟨j,_,h⟩ := Finset.mem_image.mp i.property
    exact ⟨j,h⟩
  choose v hv using onto
  let M := (polyRows T).map (eval x)
  have eq : (M.submatrix a id).submatrix v id = rowTest M s id := by
    ext i k
    simp [rowTest,hv]
  have le := (M.submatrix a id).rank_submatrix_le v id
  rw [eq] at le
  exact ((rowTest ((polyRows T).map (eval y)) s id).rank_submatrix_le u id).trans
    ((best s id y).trans le)

/-- The columns of a product change are pure tensors. A further linear map
on each axis, possibly singular, just changes these three lists of columns. -/
private theorem absorb (x : Params m n p → F) (A : Module.End F (Fin m → F))
    (B : Module.End F (Fin n → F)) (C : Module.End F (Fin p → F)) :
    ∃ y : Params m n p → F, (tripleMap A B C).comp (change x) = change y := by
  let X (j i : Fin m) := x (.inl (i,j))
  let Y (j i : Fin n) := x (.inr (.inl (i,j)))
  let Z (j i : Fin p) := x (.inr (.inr (i,j)))
  let y : Params m n p → F
    | .inl (i,j) => A (X j) i
    | .inr (.inl (i,j)) => B (Y j) i
    | .inr (.inr (i,j)) => C (Z j) i
  have right {l : ℕ} (L : Module.End F (Fin l → F)) (v : Fin l → F) (r : F) (i : Fin l) :
      L (fun j => v j * r) i = L v i * r := by
    simpa only [Pi.smul_def,smul_eq_mul,mul_comm] using congrFun (map_smul L r v) i
  have col (j : Grid m n p) : tripleMap A B C (fun i => matrix x i j) =
      fun i => matrix y i j := by
    funext t
    change A (fun a => B (fun b => C ((X j.1 a * Y j.2.1 b) • Z j.2.2) t.2.2)
      t.2.1) t.1 = A (X j.1) t.1 * B (Y j.2.1) t.2.1 * C (Z j.2.2) t.2.2
    simp only [map_smul,Pi.smul_apply,smul_eq_mul]
    have left (a : Fin m) : B (fun b => X j.1 a * Y j.2.1 b) t.2.1 =
        X j.1 a * B (Y j.2.1) t.2.1 := congrFun (map_smul B (X j.1 a) (Y j.2.1)) _
    simp_rw [right B _ (C (Z j.2.2) t.2.2),left,right A]
  have expand (z : Params m n p → F) (T : Grid m n p → F) :
      change z T = ∑ j, T j • fun i => matrix z i j := by
    funext i
    simp only [change_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,matrix,Matrix.of_apply,mul_comm]
  refine ⟨y,LinearMap.ext fun T => ?_⟩
  simp only [LinearMap.comp_apply,expand,map_sum,map_smul,col]

private theorem entry_rank [Fintype K] [Fintype D] {U : Submodule F (Grid m n p → F)}
    (b : Basis K F U) (f : D → Grid m n p) (x : Params m n p → F) :
    finrank F ((U.map (change x)).map (LinearMap.funLeft F F f)) =
      (((polyRows (fun k => (b k).val)).map (eval x)).submatrix (key ∘ f) id).rank := by
  let M := ((polyRows (fun k => (b k).val)).map (eval x)).submatrix (key ∘ f) id
  let L := LinearMap.funLeft F F f
  have expand (w : K → F) : M.mulVecLin w = L (change x (∑ k, w k • b k : U).val) := by
    funext i
    change (∑ k, M i k * w k) = coordinates x (key (f i)) (U.subtype _)
    simp only [M,Matrix.submatrix_apply,Function.comp_apply,id_eq,eval_rows,map_sum,map_smul,
      smul_eq_mul,Submodule.subtype_apply,mul_comm]
  have eq : (U.map (change x)).map L = M.mulVecLin.range := by
    ext v
    constructor
    · rintro ⟨_,⟨T,hT,rfl⟩,rfl⟩
      exact ⟨b.repr ⟨T,hT⟩,by rw [expand,b.sum_repr]⟩
    · rintro ⟨w,rfl⟩
      rw [expand]
      exact Submodule.mem_map_of_mem (Submodule.mem_map_of_mem (∑ k, w k • b k : U).property)
  change finrank F ((U.map (change x)).map L) = finrank F M.mulVecLin.range
  rw [eq]

private theorem best_of_maximal [Fintype K] {U : Submodule F (Grid m n p → F)}
    (b : Basis K F U) {x : Params m n p → F}
    (h : MaximalTests (polyRows fun k => (b k).val) x) : Best (U.map (change x)) := by
  intro D _ f A B C
  obtain ⟨y,eq⟩ := absorb x A B C
  rw [Submodule.map_comp,← Submodule.map_comp (change x) (tripleMap A B C),eq,
    entry_rank b,entry_rank b]
  exact maximal_rows h (key ∘ f) y

/-- Simultaneously maximize all entry ranks and obtain downward-closed
lexicographic pivot sets, with the parameters in the prescribed subfield. -/
theorem common_best_spaces [Finite J] (B : Subfield F) [Infinite B]
    (U : J → Submodule F (Grid m n p → F)) :
    ∃ x : Params m n p → F, (∀ a, x a ∈ B) ∧ Function.Injective (change x) ∧
      ∀ j, Best ((U j).map (change x)) ∧ IsLowerSet (indices ((U j).map (change x))) := by
  let b j := Module.finBasis F (U j)
  let D : Option J → Type
    | none => Grid m n p
    | some j => Fin (finrank F (U j))
  let _ : ∀ j, Fintype (D j) := fun j => by cases j <;> simp only [D] <;> infer_instance
  let T : ∀ j, D j → Grid m n p → F
    | none => fun i => Pi.single i 1
    | some j => fun k => (b j k).val
  obtain ⟨z,h⟩ := maximal_tests B (D := D) (fun j => polyRows (T j))
  let x : Params m n p → F := fun a => z a
  refine ⟨x,fun a => (z a).property,?_,fun j => ⟨best_of_maximal (b j) (h (some j)),?_⟩⟩
  · have full (y : Params m n p → F) :
        ((polyRows (T none)).map (eval y)).submatrix key id = matrix y := by
      ext i k
      rw [Matrix.submatrix_apply,eval_rows]
      change change y (Pi.single k 1) i = matrix y i k
      simp [change_apply,Pi.single_apply,matrix]
    apply change_injective
    intro y
    have le := maximal_rows (h none) key y
    rwa [full,full] at le
  · apply changed_down
    intro v u le pivot
    exact down_pivots (b j) (x := x) (h (some j)) le.1 le.2.1 le.2.2 pivot

/-- The augmented spaces have maximal entry ranks in the same product basis
that puts each singleton space in initial position. -/
theorem common_best [Finite J] [Nonempty (Grid m n p)] (B : Subfield F) [Infinite B]
    (S U : J → Submodule F (Grid m n p → F)) (H : ∀ j, Presentation (S j) (U j) q) :
    ∃ x : Params m n p → F, (∀ a, x a ∈ B) ∧ Function.Injective (change x) ∧
      (∀ j, Best ((U j).map (change x))) ∧
      ∃ G : ∀ j, Presentation ((S j).map (change x)) ((U j).map (change x)) q,
        ∀ j, initial (G j).X ∧ initial (G j).Y ∧ initial (G j).Z := by
  let spaces : J × Fin 4 → Submodule F (Grid m n p → F)
    | (j,0) => U j
    | (j,1) => BandAxis.lift ex (H j).X
    | (j,2) => BandAxis.lift ey (H j).Y
    | (j,3) => BandAxis.lift ez (H j).Z
  obtain ⟨x,base,inj,h⟩ := common_best_spaces B spaces
  obtain ⟨⟨A⟩,⟨D⟩,⟨E⟩⟩ := actions inj
  refine ⟨x,base,inj,fun j => (h (j,0)).1,fun j => moved (H j) A D E,fun j => ?_⟩
  exact ⟨A.faithful inj (fun _ _ _ le => ⟨le,le_rfl,le_rfl⟩) (H j).X (h (j,1)).2,
    D.faithful inj (fun _ _ _ le => ⟨le_rfl,le,le_rfl⟩) (H j).Y (h (j,2)).2,
    E.faithful inj (fun _ _ _ le => ⟨le_rfl,le_rfl,le⟩) (H j).Z (h (j,3)).2⟩

#check common_best_spaces
#print axioms common_best_spaces
#check common_best
#print axioms common_best
end SliceCore.Corner.Cross
