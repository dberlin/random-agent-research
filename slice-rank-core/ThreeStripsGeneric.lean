module

public import CommonProbe

@[expose] public section
noncomputable section
namespace SliceCore.Block.TensorBasis
open Classical Module MvPolynomial

variable {m n p : ℕ} {F : Type} [Field F]

/-- Exchange two levels independently on each axis. -/
def switch (a b i : Grid m n p) : Grid m n p :=
  (Equiv.swap a.1 b.1 i.1, Equiv.swap a.2.1 b.2.1 i.2.1, Equiv.swap a.2.2 b.2.2 i.2.2)

@[simp] theorem switch_left (a b : Grid m n p) : switch a b a = b := by simp [switch]

/-- Only the zero pattern and one marked nonzero are transported, not the
values of entries. This condition survives elimination of singleton cylinders. -/
def StripGeneric (U : Submodule F (Grid m n p → F)) : Prop :=
  ∀ a b : Grid m n p, ∀ T ∈ U, T b ≠ 0 →
    ∃ W ∈ U, W a ≠ 0 ∧ ∀ i, T (switch a b i) = 0 → W i = 0

private theorem row_jump {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] (M : Matrix I K F)
    (s : Finset I) (a : I) (r : I → I) :
    (rowTest M s r).rank < (rowTest M (insert a s) r).rank ↔
    ∃ w, M.mulVecLin w (r a) ≠ 0 ∧ ∀ i ∈ s, M.mulVecLin w (r i) = 0 := by
  let L := (rowTest M s r).mulVecLin
  let R := (rowTest M (insert a s) r).mulVecLin
  have test (d : Finset I) (w : K → F) : w ∈ (rowTest M d r).mulVecLin.ker ↔
      ∀ i ∈ d, M.mulVecLin w (r i) = 0 := by
    rw [LinearMap.mem_ker]
    exact ⟨fun h i hi => congrFun h ⟨i,hi⟩,fun h => funext fun i => h i i.property⟩
  have sub : R.ker ≤ L.ker := fun w h => (test s w).mpr fun i hi =>
    (test _ w).mp h i (Finset.mem_insert_of_mem hi)
  have l := L.finrank_range_add_finrank_ker
  have r' := R.finrank_range_add_finrank_ker
  change finrank F L.range < finrank F R.range ↔ _
  constructor
  · intro lt
    by_contra! h
    have rev : L.ker ≤ R.ker := by
      intro w hw
      apply (test _ w).mpr
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · by_contra ne
        obtain ⟨j,hj,nz⟩ := h w ne
        exact nz ((test s w).mp hw j hj)
      exact (test s w).mp hw i hi
    have := Submodule.finrank_mono rev
    omega
  · rintro ⟨w,ne,zero⟩
    have strict : R.ker < L.ker := lt_of_le_not_ge sub fun h =>
      ne ((test _ w).mp (h ((test s w).mpr zero)) a (Finset.mem_insert_self _ _))
    have := Submodule.finrank_lt_finrank_of_lt strict
    omega

private def rowPolys {K : Type} (v : K → Grid m n p → F) :=
  (polyRows v).submatrix key id

private theorem row_eval {K : Type} (v : K → Grid m n p → F) (x : Params m n p → F)
    (i : Grid m n p) (k : K) : (rowPolys v).map (eval x) i k = change x (v k) i :=
  eval_rows v x (key i) k

private theorem generic_of_max {K : Type} [Fintype K] {U : Submodule F (Grid m n p → F)}
    (e : Basis K F U) (x : Params m n p → F)
    (best : MaximalTests (rowPolys fun k => (e k).val) x) : StripGeneric (U.map (change x)) := by
  let v k := (e k).val
  let M := (rowPolys v).map (eval x)
  have expand (w : K → F) (i : Grid m n p) :
      M.mulVecLin w i = change x (∑ k, w k • e k : U).val i := by
    change (∑ k, M i k * w k) = change x (U.subtype _) i
    simp only [M,row_eval,v,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      Submodule.subtype_apply,mul_comm]
  rintro a b _ ⟨T,hT,rfl⟩ nz
  let τ := switch a b
  let y : Params m n p → F
    | .inl (i,j) => x (.inl (Equiv.swap a.1 b.1 i,j))
    | .inr (.inl (i,j)) => x (.inr (.inl (Equiv.swap a.2.1 b.2.1 i,j)))
    | .inr (.inr (i,j)) => x (.inr (.inr (Equiv.swap a.2.2 b.2.2 i,j)))
  have perm : (rowPolys v).map (eval y) = M.submatrix τ id := by
    ext i k
    unfold M
    rw [Matrix.submatrix_apply, row_eval, row_eval]
    rfl
  have same (s : Finset (Grid m n p)) : (rowTest M s τ).rank = (rowTest M s id).rank := by
    have h := best s τ y
    have g := best s id y
    change (rowTest ((rowPolys v).map (eval y)) _ _).rank ≤ _ at h g
    rw [perm] at h g
    have undo : rowTest (M.submatrix τ id) s τ = rowTest M s id := by
      ext i k
      change M (τ (τ i.val)) k = M i.val k
      simp [τ,switch]
    rw [undo] at h
    exact le_antisymm g h
  let s := Finset.univ.filter fun i => change x T (τ i) = 0
  have jump : (rowTest M s τ).rank < (rowTest M (insert a s) τ).rank := by
    apply (row_jump M s a τ).mpr
    refine ⟨e.repr ⟨T,hT⟩,?_,fun i hi => ?_⟩
    · rw [expand,e.sum_repr,show τ a = b from switch_left a b]
      exact nz
    rw [expand,e.sum_repr]
    exact (Finset.mem_filter.mp hi).2
  rw [same,same] at jump
  obtain ⟨w,hit,zero⟩ := (row_jump M s a id).mp jump
  refine ⟨_,Submodule.mem_map_of_mem (∑ k, w k • e k : U).property,?_,fun i hi => ?_⟩
  · rw [← expand]; exact hit
  rw [← expand]
  exact zero i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)

/-- All row subsets, for all the augmented spaces, have maximal rank at
one common product basis. Changing the row labels therefore preserves every
rank jump, including those defined only after singleton elimination. -/
theorem strip_bases {J : Type} [Finite J] (B : Subfield F) [Infinite B]
    (U : J → Submodule F (Grid m n p → F)) :
    ∃ x : Params m n p → F, (∀ a, x a ∈ B) ∧ Function.Injective (change x) ∧
      ∀ j, StripGeneric ((U j).map (change x)) := by
  let e j := Module.finBasis F (U j)
  let D : Option J → Type
    | none => Grid m n p
    | some j => Fin (finrank F (U j))
  let _ : ∀ j, Fintype (D j) := fun j => by cases j <;> simp only [D] <;> infer_instance
  let T : ∀ j, D j → Grid m n p → F
    | none => fun i => Pi.single i 1
    | some j => fun i => (e j i).val
  obtain ⟨z,h⟩ := maximal_tests B (D := D) (fun j => rowPolys (T j))
  let x : Params m n p → F := fun a => z a
  refine ⟨x,fun a => (z a).property,?_,fun j => generic_of_max (e j) x (h (some j))⟩
  apply change_injective
  intro y
  let s := (Finset.univ : Finset (Grid m n p))
  let r : ↥s → Grid m n p := Subtype.val
  have rows (w : Params m n p → F) :
      rowTest ((rowPolys (T none)).map (eval w)) s id = (matrix w).submatrix r id := by
    ext i k
    change (rowPolys (T none)).map (eval w) i.val k = matrix w i.val k
    rw [row_eval]
    change change w (Pi.single k 1) i.val = _
    simp [change_apply,Pi.single_apply,matrix]
  have best := h none s id y
  rw [rows,rows] at best
  let l : Grid m n p → ↥s := fun i => ⟨i,Finset.mem_univ _⟩
  exact (((matrix y).submatrix r id).rank_submatrix_le l id).trans
    (best.trans ((matrix x).rank_submatrix_le r id))

private theorem keep_swap {r : ℕ} (f : Fin r ↪o Fin m) (i j k : Fin r) :
    Equiv.swap (f i) (f j) (f k) = f (Equiv.swap i j k) := by
  by_cases hi : k = i
  · subst k; simp
  by_cases hj : k = j
  · subst k; simp
  rw [Equiv.swap_apply_of_ne_of_ne (f.injective.ne hi) (f.injective.ne hj),
    Equiv.swap_apply_of_ne_of_ne hi hj]

private theorem off_swap {r : ℕ} (f : Fin r ↪o Fin m) (i j : Fin r) (k : Fin m)
    (h : Equiv.swap (f i) (f j) k ∈ Set.range f) : k ∈ Set.range f := by
  obtain ⟨a,ha⟩ := h
  exact ⟨Equiv.swap i j a,by rw [← keep_swap,ha,Equiv.swap_apply_self]⟩

/-- Extend an element of the quotient by zero. These representatives are
still in the augmented space. Swaps of retained levels preserve their zero
boundary, so they descend without any genericity assumption on a quotient. -/
theorem StripGeneric.quotient {q : ℕ} {S U : Submodule F (Grid m n p → F)}
    (gen : StripGeneric U) (H : Presentation S U q) (le : S ≤ U)
    (A : AxisCut H.X) (B : AxisCut H.Y) (C : AxisCut H.Z) :
    StripGeneric (U.map (tripleMap A.out B.out C.out)) := by
  let E := tripleMap A.ext B.ext C.ext
  let O := tripleMap A.out B.out C.out
  let d := retained A B C
  have keep (a b i) : switch (d a) (d b) (d i) = d (switch a b i) := by
    simp only [d,retained,switch,keep_swap]
  have read (T) (i) : E T (d i) = T i := tripleMap_ext_keep A B C T i.1 i.2.1 i.2.2
  rintro a b _ ⟨T,hT,rfl⟩ nz
  have ext : E (O T) ∈ U := by
    have h := U.sub_mem hT (le (H.correction A B C T))
    rwa [sub_sub_cancel] at h
  obtain ⟨W,hW,ne,zeros⟩ := gen (d a) (d b) _ ext (by rw [read]; exact nz)
  let w := fun i => W (d i)
  have recover : E w = W := by
    funext i
    by_cases hi : i.1 ∈ Set.range A.keep ∧ i.2.1 ∈ Set.range B.keep ∧ i.2.2 ∈ Set.range C.keep
    · obtain ⟨⟨u,hu⟩,⟨v,hv⟩,⟨r,hr⟩⟩ := hi
      rw [show i = d (u,v,r) from (Prod.ext hu (Prod.ext hv hr)).symm,read]
    refine (tripleMap_ext_off A B C w i hi).trans (zeros i ?_).symm
    apply tripleMap_ext_off
    exact fun h => hi ⟨off_swap A.keep a.1 b.1 i.1 h.1,
      off_swap B.keep a.2.1 b.2.1 i.2.1 h.2.1,off_swap C.keep a.2.2 b.2.2 i.2.2 h.2.2⟩
  refine ⟨w,⟨W,hW,?_⟩,ne,fun i hi => zeros (d i) ?_⟩
  · exact ((congrArg O recover).symm.trans (tripleMap_out_ext A B C w))
  rw [keep,read]
  exact hi

#check StripGeneric.quotient
#print axioms StripGeneric.quotient
#check strip_bases
#print axioms strip_bases
end SliceCore.Block.TensorBasis
