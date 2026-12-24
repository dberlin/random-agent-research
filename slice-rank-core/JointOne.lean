module

public import JointKernel

@[expose] public section
noncomputable section
namespace SliceCore.Block.JointKernel
open Classical Module Submodule

variable {F X Y H : Type*} [Field F] [Fintype Y]

/-- Simultaneous evaluation on the columns indexed by `H`. -/
def columnEvaluation (y : H → Y → F) : (X → Y → F) →ₗ[F] (H → X → F) where
  toFun A := fun t i => ∑ j, y t j * A i j
  map_add' _ _ := by simp [mul_add, Finset.sum_add_distrib, Pi.add_def]
  map_smul' c _ := by simp [Pi.smul_def, Finset.mul_sum, mul_left_comm c]

def columnKernel (W : Submodule F (X → Y → F)) (y : H → Y → F) :=
  W ⊓ LinearMap.ker (columnEvaluation y)

/-- Theorem 24, only `X` allowed. Differentiating at one coordinate of
one test column realizes a kernel matrix column in precisely that slot. -/
theorem column_image [Finite H] (W : Submodule F (X → Y → F)) (y : H → Y → F)
    (dy : Partials W (columnKernel W y) (Function.uncurry y) (fun _ : Empty => 0)) :
    Submodule.pi Set.univ (fun _ : H => columns (columnKernel W y)) ≤
      W.map (columnEvaluation y) := by
  rw [← Submodule.iSup_map_single]
  refine iSup_le fun s => map_le_iff_le_comap.mpr (span_le.mpr ?_)
  rintro _ ⟨⟨A,j⟩,rfl⟩
  obtain ⟨D,dj,_,stable⟩ := dy (s,j)
  have d (t : H) (k : Y) : D (y t k) = if (s,j) = (t,k) then 1 else 0 := by
    by_cases h : (s,j) = (t,k) <;>
      simpa only [Function.uncurry_apply_pair, h, ite_true, ite_false] using dj (t,k)
  have zero : columnEvaluation y A.val = 0 := A.property.2
  refine ⟨-derivative D A.val, W.neg_mem (stable A), ?_⟩
  rw [map_neg, LinearMap.single_apply]
  funext t i
  change -(∑ k, y t k * D (A.val i k)) = _
  have eq : ∑ k, y t k * A.val i k = 0 := congrFun (congrFun zero t) i
  have h := congrArg D eq
  simp only [map_sum, D.leibniz, smul_eq_mul, Finset.sum_add_distrib, map_zero] at h
  calc
    _ = ∑ k, D (y t k) * A.val i k := by
      rw [neg_eq_iff_add_eq_zero]
      simpa only [mul_comm, add_comm] using h
    _ = _ := by
      by_cases e : s = t
      · subst t
        simp [d, ite_mul]
      · simp [d, e]

variable [Fintype X]

/-- With `h = card H` generic tests, the entire column support costs
at least `h` dimensions per independent vector in the evaluation image. -/
theorem finrank_columns_le [Fintype H] (W : Submodule F (X → Y → F)) (y : H → Y → F)
    (dy : Partials W (columnKernel W y) (Function.uncurry y) (fun _ : Empty => 0)) :
    Fintype.card H * finrank F (columns (columnKernel W y)) ≤ finrank F W := by
  let U := columns (columnKernel W y)
  have inj : Function.Injective (U.subtype.compLeft H) :=
    fun _ _ h => funext fun t => Subtype.ext (congrFun h t)
  have dim := (LinearEquiv.ofInjective _ inj).finrank_eq
  rw [LinearMap.range_compLeft, range_subtype, Module.finrank_pi_fintype] at dim
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at dim
  rw [dim]
  exact (Submodule.finrank_mono (column_image W y dy)).trans (Submodule.finrank_map_le _ _)

/-- The one-axis local price bounds the remaining kernel even without
genericity: every kernel member has all columns in its joint support. -/
theorem finrank_columnKernel_le (W : Submodule F (X → Y → F)) (y : H → Y → F)
    (e : ℕ) (price : ∀ U : Submodule F (X → F),
      finrank F (W ⊓ cylinders U ⊥ : Submodule F (X → Y → F)) ≤ finrank F U + e) :
    finrank F (columnKernel W y) ≤ finrank F (columns (columnKernel W y)) + e := by
  apply le_trans _ (price (columns (columnKernel W y)))
  apply Submodule.finrank_mono
  intro A hA
  refine ⟨hA.1, Submodule.mem_sup_left ((mem_iInf _).mpr (fun j => ?_))⟩
  exact subset_span ⟨(⟨A,hA⟩,j), rfl⟩

#check column_image
#print axioms column_image
#check finrank_columns_le
#print axioms finrank_columns_le
#check finrank_columnKernel_le
#print axioms finrank_columnKernel_le

end SliceCore.Block.JointKernel
