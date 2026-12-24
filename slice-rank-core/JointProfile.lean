module

public import JointRectangle

@[expose] public section
noncomputable section
namespace SliceCore.Block.JointKernel
open Classical Module Submodule

variable {F X Y J : Type} [Field F] {q s t : ℕ}

def readings (r : Fin s → Dual F (X → F)) (c : Fin t → Dual F (Y → F)) :
    (X → Y → F) →ₗ[F] ((Fin s → Y → F) × (Fin t → X → F)) :=
  (LinearMap.pi fun i => rowOutput (r i)).prod (LinearMap.pi fun j => colOutput (c j))

/-- Discard just the common kernel of the readings. -/
private theorem visible (W : Submodule F (X → Y → F))
    (r : Fin s → Dual F (X → F)) (c : Fin t → Dual F (Y → F)) :
    ∃ U ≤ W, Detects U r c ∧ W.map (readings r c) = U.map (readings r c) := by
  let E := readings r c
  obtain ⟨V,h⟩ := (W ⊓ LinearMap.ker E : Submodule F (X → Y → F)).exists_isCompl
  refine ⟨W ⊓ V,inf_le_left,?_,le_antisymm ?_ (map_mono inf_le_left)⟩
  · intro M hm hr hc
    have z : E M = 0 := Prod.ext (funext hr) (funext hc)
    have m : M ∈ (W ⊓ LinearMap.ker E) ⊓ V := ⟨⟨hm.1,LinearMap.mem_ker.mpr z⟩,hm.2⟩
    rwa [h.inf_eq_bot,mem_bot] at m
  · rintro _ ⟨M,hm,rfl⟩
    obtain ⟨a,b,eq,_⟩ := Submodule.existsUnique_add_of_isCompl h M
    have hb : b.val ∈ W := by
      rw [← W.add_mem_iff_right a.property.1, eq]
      exact hm
    refine ⟨b,⟨hb,b.property⟩,?_⟩
    change E b.val = E M
    rw [← eq, map_add, LinearMap.mem_ker.mp a.property.2, zero_add]

variable [Fintype X] [Fintype Y]

private theorem rank_witness (W : Submodule F (X → Y → F)) (dim : finrank F W ≤ q)
    (r : Fin s → Dual F (X → F)) (c : Fin t → Dual F (Y → F)) :
    ∃ (P : (X → F) →ₗ[F] (Fin q → F)) (Q : (Y → F) →ₗ[F] (Fin q → F)),
      finrank F (W.map (readings r c)) ≤
        finrank F (W.map ((sample (cross q s t)).comp (compressPair P Q))) := by
  obtain ⟨U,le,det,same⟩ := visible W r c
  obtain ⟨P,Q,sep⟩ := cross_witness U r c det ((Submodule.finrank_mono le).trans dim)
  let L := (sample (cross q s t)).comp (compressPair P Q)
  refine ⟨P,Q,?_⟩
  rw [same]
  exact (Submodule.finrank_map_le _ _).trans (((faithful U L).mp sep).trans
    (Submodule.finrank_mono (map_mono le)))

private theorem pull_rank (W : Submodule F (X → Y → F))
    (P : (X → F) →ₗ[F] (Fin q → F)) (Q : (Y → F) →ₗ[F] (Fin q → F)) :
    finrank F (W.map ((sample (cross q s t)).comp (compressPair P Q))) ≤
      finrank F (W.map (readings (fun i => (initial q s i).comp P)
        (fun j => (initial q t j).comp Q))) := by
  let L := (sample (cross q s t)).comp (compressPair P Q)
  let E := readings (fun i => (initial q s i).comp P) (fun j => (initial q t j).comp Q)
  have sub : LinearMap.ker (E.domRestrict W) ≤ LinearMap.ker (L.domRestrict W) := by
    intro M h
    have z : E M.val = 0 := LinearMap.mem_ker.mp h
    apply LinearMap.mem_ker.mpr
    apply cross_zero (compressPair P Q M.val)
    · intro i
      rw [rowOutput_compressPair]
      exact (congrArg Q (congrFun (congrArg Prod.fst z) i)).trans (map_zero Q)
    · intro j
      rw [colOutput_compressPair]
      exact (congrArg P (congrFun (congrArg Prod.snd z) j)).trans (map_zero P)
  have a := (L.domRestrict W).finrank_range_add_finrank_ker
  have b := (E.domRestrict W).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at a b
  have le := Submodule.finrank_mono sub
  change finrank F (W.map L) ≤ finrank F (W.map E)
  omega

/-- The fixed initial cross realizes the maximum even for incomplete readings.
Index by (space, row budget, column budget) to maximize the full profile. -/
theorem common_profile [Finite J] (B : Subfield F) [Infinite B]
    (W : J → Submodule F (X → Y → F)) (s t : J → ℕ) (dim : ∀ j, finrank F (W j) ≤ q) :
    ∃ (P : (X → F) →ₗ[F] (Fin q → F)) (Q : (Y → F) →ₗ[F] (Fin q → F)),
      (∀ u : X → F, (∀ x, u x ∈ B) → ∀ i, P u i ∈ B) ∧
      (∀ v : Y → F, (∀ y, v y ∈ B) → ∀ i, Q v i ∈ B) ∧
      ∀ j, IsGreatest {n | ∃ (r : Fin (s j) → Dual F (X → F)) (c : Fin (t j) → Dual F (Y → F)),
        n = finrank F ((W j).map (readings r c))}
        (finrank F ((W j).map ((sample (cross q (s j) (t j))).comp (compressPair P Q)))) := by
  obtain ⟨P,Q,hP,hQ,maximal⟩ := common_sample_rank B W (fun j => cross q (s j) (t j))
  have upper (j : J) (r : Fin (s j) → Dual F (X → F)) (c : Fin (t j) → Dual F (Y → F)) :
      finrank F ((W j).map (readings r c)) ≤
        finrank F ((W j).map ((sample (cross q (s j) (t j))).comp (compressPair P Q))) := by
    obtain ⟨A,D,h⟩ := rank_witness (W j) (dim j) r c
    exact h.trans (maximal j A D)
  refine ⟨P,Q,hP,hQ,fun j => ⟨⟨_,_,le_antisymm (pull_rank (W j) P Q) (upper j _ _)⟩,?_⟩⟩
  rintro _ ⟨r,c,rfl⟩
  exact upper j r c

#check common_profile
#print axioms common_profile
end SliceCore.Block.JointKernel
