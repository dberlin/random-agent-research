module

public import BandDetect

@[expose] public section
noncomputable section
namespace SliceCore.Block.TensorBasis.BandAxis
open Classical Module Band.Geometry
variable {F D : Type} [Field F] {m n p l : ℕ}

/-- A singleton space can be tested in the same ambient grid as the augmented
systems by making its entries constant on the two other axes. -/
def lift (e : Grid m n p ≃ Fin l × D) (W : Submodule F (Fin l → F)) :=
  W.map (LinearMap.funLeft F F fun t => (e t).1)

structure Action (x : Params m n p → F) (e : Grid m n p ≃ Fin l × D) where
  axis : (Fin l → F) →ₗ[F] (Fin l → F)
  other : (D → F) →ₗ[F] (D → F)
  inj : Function.Injective axis
  onto : Function.Surjective other
  prod : ∀ (v : Fin l → F) (u : D → F),
    change x (fun t => v (e t).1 * u (e t).2) = fun t => axis v (e t).1 * other u (e t).2

variable {x : Params m n p → F} {e : Grid m n p ≃ Fin l × D}

/-- An invertible product change induces automorphisms on both factors. -/
theorem action [Fintype D] [Nonempty (Grid m n p)] (inj : Function.Injective (change x))
    (A : Matrix (Fin l) (Fin l) F) (N : Matrix D D F)
    (fac : ∀ i j, matrix x i j = A (e i).1 (e j).1 * N (e i).2 (e j).2) :
    Nonempty (Action x e) := by
  have act (v : Fin l → F) (u : D → F) : change x (fun t => v (e t).1 * u (e t).2) =
      fun t => A.mulVecLin v (e t).1 * N.mulVecLin u (e t).2 := by
    funext i
    change (∑ j, matrix x i j * (v (e j).1 * u (e j).2)) = _
    rw [← Equiv.sum_comp e.symm,Fintype.sum_prod_type]
    simp only [fac,Equiv.apply_symm_apply,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Finset.sum_mul]
    simp only [Finset.mul_sum,mul_assoc,mul_comm,mul_left_comm]
  obtain ⟨i,d⟩ := e (Classical.arbitrary _)
  refine ⟨A.mulVecLin,N.mulVecLin,?_,LinearMap.injective_iff_surjective.mp ?_,act⟩
  · intro v w h
    have eq := act v (fun _ => 1)
    rw [h,← act] at eq
    funext j
    simpa using congrFun (inj eq) (e.symm (j,d))
  · intro v w h
    have eq := act (fun _ => 1) v
    rw [h,← act] at eq
    funext k
    simpa using congrFun (inj eq) (e.symm (i,k))

private def cylinder (e : Grid m n p ≃ Fin l × D) (W : Submodule F (Fin l → F)) :
    Submodule F (Grid m n p → F) where
  carrier := {T | ∀ d, (fun i => T (e.symm (i,d))) ∈ W}
  add_mem' ha hb d := W.add_mem (ha d) (hb d)
  zero_mem' _ := W.zero_mem
  smul_mem' r _ h d := W.smul_mem r (h d)

private theorem product_mem {W : Submodule F (Fin l → F)} {v : Fin l → F} (hv : v ∈ W)
    (u : D → F) : (fun t => v (e t).1 * u (e t).2) ∈ cylinder e W := by
  intro d
  simpa only [Equiv.apply_symm_apply,Pi.smul_def,smul_eq_mul,mul_comm] using W.smul_mem (u d) hv

section
variable [Fintype D]

private theorem cyl_le {W : Submodule F (Fin l → F)} {S : Submodule F (Grid m n p → F)}
    (h : ∀ v ∈ W, ∀ u : D → F, (fun t => v (e t).1 * u (e t).2) ∈ S) : cylinder e W ≤ S := by
  intro T ht
  have eq : T = ∑ d : D, fun t => T (e.symm ((e t).1,d)) * (if (e t).2 = d then 1 else 0) := by
    funext t
    simp [Finset.sum_apply,mul_ite]
  rw [eq]
  exact S.sum_mem fun d _ => h _ (ht d) (fun i => if i = d then 1 else 0)

/-- Transport both inclusions of a singleton cylinder without any choice of
basis for its generating list. -/
private theorem Action.cylinder_map (a : Action x e) (W : Submodule F (Fin l → F)) :
    (cylinder e W).map (change x) = cylinder e (W.map a.axis) := by
  apply le_antisymm
  · apply Submodule.map_le_iff_le_comap.mpr
    apply cyl_le
    intro v hv u
    rw [Submodule.mem_comap,a.prod]
    exact product_mem (Submodule.mem_map_of_mem hv) _
  · apply cyl_le
    rintro _ ⟨v,hv,rfl⟩ u
    obtain ⟨w,rfl⟩ := a.onto u
    exact ⟨_,product_mem hv w,a.prod v w⟩

theorem Action.send (a : Action x e) {W : Submodule F (Fin l → F)} {T : Grid m n p → F}
    (h : ∀ d, (fun i => T (e.symm (i,d))) ∈ W) :
    ∀ d, (fun i => change x T (e.symm (i,d))) ∈ W.map a.axis := by
  change change x T ∈ cylinder e (W.map a.axis)
  rw [← a.cylinder_map]
  exact Submodule.mem_map_of_mem h

theorem Action.pull (a : Action x e) {W : Submodule F (Fin l → F)}
    {S : Submodule F (Grid m n p → F)}
    (mem : ∀ T : Grid m n p → F, (∀ d, (fun i => T (e.symm (i,d))) ∈ W) → T ∈ S)
    (T : Grid m n p → F) (h : ∀ d, (fun i => T (e.symm (i,d))) ∈ W.map a.axis) :
    T ∈ S.map (change x) := by
  have sub : cylinder e W ≤ S := fun v => mem v
  apply Submodule.map_mono sub
  rw [a.cylinder_map]
  exact h

end

theorem Action.pair_mem (a : Action x e) {S : Submodule F (Grid m n p → F)} (f : D → F)
    (h : ∀ v : Fin l → F, (fun t => f (e t).2 * v (e t).1) ∈ S) (u : Fin l → F) :
    (fun t => a.other f (e t).2 * u (e t).1) ∈ S.map (change x) := by
  obtain ⟨v,rfl⟩ := LinearMap.injective_iff_surjective.mp a.inj u
  exact ⟨_,h v,by simpa only [mul_comm] using a.prod v f⟩

theorem Action.pair_map (a : Action x e) (f : D → F) (v : Fin l → F) :
    change x (fun t => f (e t).2 * v (e t).1) = fun t => a.other f (e t).2 * a.axis v (e t).1 := by
  simpa only [mul_comm] using a.prod v f

/-- Every pivot coordinate is strictly below the dimension of a downset
space: all preceding sites along the same line are also pivots. -/
private theorem pivot_bound (U : Submodule F (Grid m n p → F)) (down : IsLowerSet (indices U))
    (dec : ∀ (d : D) (i j : Fin l), i ≤ j → e.symm (i,d) ≤ e.symm (j,d))
    (t : Grid m n p) (ht : t ∈ indices U) : (e t).1.val < finrank F U := by
  let P := probePivots raw U
  let emb (i : Fin ((e t).1.val+1)) : Fin l :=
    ⟨i.val,lt_of_le_of_lt (Nat.le_of_lt_succ i.isLt) (e t).1.isLt⟩
  let f (i : Fin ((e t).1.val+1)) : ↥P := ⟨key (e.symm (emb i,(e t).2)),down
    (show e.symm (emb i,(e t).2) ≤ t from (dec _ _ (e t).1 (Nat.le_of_lt_succ i.isLt)).trans_eq
      (e.symm_apply_apply t)) ht⟩
  have inj : Function.Injective f := by
    intro i j h
    have eq := e.symm.injective (key.injective (congrArg Subtype.val h))
    exact Fin.ext (congrArg (fun p => p.1.val) eq)
  have le := LinearMap.finrank_le_finrank_of_surjective (pivotRestriction_surjective raw U)
  rw [finrank_pi] at le
  exact Nat.succ_le_iff.mp (by
    simpa only [Fintype.card_fin] using (Fintype.card_le_of_injective f inj).trans le)

/-- The common pivot specialization also enforces the three initial singleton
conditions by testing the lifted spaces, with no additional genericity hypothesis. -/
theorem Action.faithful [Nonempty (Grid m n p)] (a : Action x e)
    (inj : Function.Injective (change x))
    (dec : ∀ (d : D) (i j : Fin l), i ≤ j → e.symm (i,d) ≤ e.symm (j,d))
    (W : Submodule F (Fin l → F)) (down : IsLowerSet (indices ((lift e W).map (change x)))) :
    initial (W.map a.axis) := by
  let U := (lift e W).map (change x)
  have bound : finrank F U ≤ finrank F (W.map a.axis) := by
    rw [← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj
      (show Function.Injective (a.axis.domRestrict W) from fun _ _ h => Subtype.ext (a.inj h))]
    exact (Submodule.finrank_map_le _ _).trans (Submodule.finrank_map_le _ _)
  rintro _ ⟨v,hv,rfl⟩ zero
  let T : Grid m n p → F := fun t => v (e t).1
  have ht : T ∈ lift e W := ⟨v,hv,rfl⟩
  have eq : change x T = 0 := by
    have hraw : Function.Injective (fun v => fun i => raw (F := F) (m := m) (n := n) (p := p) i v) :=
      fun _ _ h => funext fun i => congrFun h (key i)
    apply congrArg (fun u : U => u.val) (a₁ := ⟨change x T,Submodule.mem_map_of_mem ht⟩) (a₂ := 0)
    apply (pivotRestriction_bijective raw hraw U).1
    rw [map_zero]
    funext j
    let t := key.symm j.val
    have h : t ∈ indices U := by
      change key (key.symm j.val) ∈ probePivots raw U
      rw [Equiv.apply_symm_apply]; exact j.property
    have factor := a.prod v (fun _ => 1)
    simp only [mul_one] at factor
    change change x (fun i => v (e i).1) t = 0
    exact (congrFun factor t).trans
      (mul_eq_zero_of_left (zero _ ((pivot_bound U down dec t h).trans_le bound)) _)
  have van := ((change x).map_eq_zero_iff inj).mp eq
  have vz : v = 0 := by
    funext i
    simpa [T] using congrFun van (e.symm (i,(e (Classical.arbitrary _)).2))
  exact vz ▸ map_zero a.axis

#check Action.faithful
#print axioms Action.faithful
end SliceCore.Block.TensorBasis.BandAxis
