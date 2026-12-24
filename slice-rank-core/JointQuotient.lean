module

public import JointKernel

@[expose] public section
noncomputable section
namespace SliceCore.Block.JointKernel
open Classical Submodule

variable {F X Y : Type} [Field F]

/-- Apply `Q` to the rows, then `P` to the resulting columns. -/
def strip (P : Module.End F (X → F)) (Q : Module.End F (Y → F)) :
    Module.End F (X → Y → F) where
  toFun M i j := P (fun k => Q (M k) j) i
  map_add' M N := by
    funext i j
    simp only [Pi.add_apply, map_add]
    exact congrFun (map_add P (fun k => Q (M k) j) (fun k => Q (N k) j)) i
  map_smul' c M := by
    funext i j
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply]
    exact congrFun (map_smul P c (fun k => Q (M k) j)) i

private theorem axis_projection (U : Submodule F (X → F)) :
    ∃ P : Module.End F (X → F), LinearMap.ker P = U ∧ ∀ x, P x - x ∈ U := by
  obtain ⟨L, hL⟩ := U.exists_isCompl
  refine ⟨LinearMap.id - U.projection L hL, ?_, ?_⟩
  · ext x
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
    exact ⟨fun h => h.symm ▸ projection_apply_mem hL x,
      fun hx => (projection_apply_of_mem_left hL hx).symm⟩
  · intro x
    rw [LinearMap.sub_apply, LinearMap.id_apply, sub_right_comm, sub_self, zero_sub]
    exact U.neg_mem (projection_apply_mem hL x)

/-- A row operation mixes columns by finite linear combinations. -/
private theorem column_mix [Fintype Y] (U : Submodule F (X → F))
    (Q : Module.End F (Y → F)) (M : X → Y → F)
    (h : ∀ j, (fun i => M i j) ∈ U) (j : Y) : (fun i => Q (M i) j) ∈ U := by
  let c := fun k : Y => Q (fun z => if k = z then 1 else 0) j
  have eq : (fun i => Q (M i) j) = ∑ k, c k • (fun i => M i k) := by
    funext i
    rw [LinearMap.pi_apply_eq_sum_univ Q (M i)]
    simp only [c, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [eq]
  exact U.sum_mem fun k _ => U.smul_mem _ (h k)

/-- Representatives modulo both cylinders, obtained from separate projections.
Only the column index `Y` needs to be finite. -/
theorem strip_exists [Fintype Y] (U : Submodule F (X → F)) (V : Submodule F (Y → F)) :
    ∃ (P : Module.End F (X → F)) (Q : Module.End F (Y → F)),
      LinearMap.ker P = U ∧ LinearMap.ker Q = V ∧
      LinearMap.ker (strip P Q) = cylinders U V ∧ ∀ M, strip P Q M - M ∈ cylinders U V := by
  obtain ⟨P, hP, dP⟩ := axis_projection U
  obtain ⟨Q, hQ, dQ⟩ := axis_projection V
  have diff (M : X → Y → F) : strip P Q M - M ∈ cylinders U V := by
    let N := fun i => Q (M i)
    exact mem_sup.mpr ⟨strip P Q M - N, (mem_iInf _).mpr (fun j => dP (fun i => N i j)),
      N - M, (mem_iInf _).mpr (fun i => dQ (M i)), sub_add_sub_cancel _ _ _⟩
  refine ⟨P, Q, hP, hQ, le_antisymm ?_ (sup_le ?_ ?_), diff⟩
  · intro M hM
    have h := diff M
    rw [LinearMap.mem_ker.mp hM, zero_sub] at h
    exact neg_mem_iff.mp h
  · intro M hM
    rw [LinearMap.mem_ker]
    funext i j
    have h := column_mix U Q M ((mem_iInf _).mp hM) j
    rw [← hP, LinearMap.mem_ker] at h
    exact congrFun h i
  · intro M hM
    have h (i : X) : Q (M i) = 0 := by
      rw [← LinearMap.mem_ker, hQ]
      exact (mem_iInf _).mp hM i
    rw [LinearMap.mem_ker]
    funext i j
    change P (fun k => Q (M k) j) i = 0
    simp only [h, Pi.zero_apply]
    exact congrFun (map_zero P) i

#check strip
#print axioms strip
#check strip_exists
#print axioms strip_exists

end SliceCore.Block.JointKernel
