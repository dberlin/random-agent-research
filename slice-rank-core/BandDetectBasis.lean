module

public import BandDetectAxis

@[expose] public section
noncomputable section
namespace SliceCore.Block.TensorBasis
open Classical Module Band.Geometry BandAxis
variable {F J : Type} [Field F] {m n p q : ℕ}

private def ex : Grid m n p ≃ Fin m × Fin n × Fin p := Equiv.refl _
private def ey : Grid m n p ≃ Fin n × Fin m × Fin p :=
  ⟨fun i => (i.2.1,i.1,i.2.2),fun i => (i.2.1,i.1,i.2.2),fun _ => rfl,fun _ => rfl⟩
private def ez : Grid m n p ≃ Fin p × Fin m × Fin n :=
  ⟨fun i => (i.2.2,i.1,i.2.1),fun i => (i.2.1,i.2.2,i.1),fun _ => rfl,fun _ => rfl⟩

private theorem actions [Nonempty (Grid m n p)] {x : Params m n p → F}
    (inj : Function.Injective (change x)) :
    Nonempty (Action x ex) ∧ Nonempty (Action x ey) ∧ Nonempty (Action x ez) := by
  let X : Matrix (Fin m) (Fin m) F := Matrix.of fun i j => x (.inl (i,j))
  let Y : Matrix (Fin n) (Fin n) F := Matrix.of fun i j => x (.inr (.inl (i,j)))
  let Z : Matrix (Fin p) (Fin p) F := Matrix.of fun i j => x (.inr (.inr (i,j)))
  let XY : Matrix (Fin m × Fin n) (Fin m × Fin n) F := Matrix.of fun i j => X i.1 j.1 * Y i.2 j.2
  let XZ : Matrix (Fin m × Fin p) (Fin m × Fin p) F := Matrix.of fun i j => X i.1 j.1 * Z i.2 j.2
  let YZ : Matrix (Fin n × Fin p) (Fin n × Fin p) F := Matrix.of fun i j => Y i.1 j.1 * Z i.2 j.2
  refine ⟨action inj X YZ (fun _ _ => mul_assoc _ _ _),action inj Y XZ ?_,
    action inj Z XY (fun _ _ => mul_comm _ _)⟩
  intro i j
  change X i.1 j.1 * Y i.2.1 j.2.1 * Z i.2.2 j.2.2 = Y i.2.1 j.2.1 * (X i.1 j.1 * Z i.2.2 j.2.2)
  ac_rfl

private def moved {S U : Submodule F (Grid m n p → F)} (H : Presentation S U q)
    {x : Params m n p → F} (A : Action x ex) (B : Action x ey) (C : Action x ez) :
    Presentation (S.map (change x)) (U.map (change x)) q where
  X := H.X.map A.axis
  Y := H.Y.map B.axis
  Z := H.Z.map C.axis
  d := H.d
  h₁ := H.h₁
  h₂ := H.h₂
  g := H.g
  P := fun l => Function.curry (C.other (Function.uncurry (H.P l)))
  Q := fun l => Function.curry (B.other (Function.uncurry (H.Q l)))
  R := fun l => Function.curry (A.other (Function.uncurry (H.R l)))
  G := fun l => change x (H.G l)
  budget := by
    have := H.budget
    have ax := Submodule.finrank_map_le A.axis H.X
    have ay := Submodule.finrank_map_le B.axis H.Y
    have az := Submodule.finrank_map_le C.axis H.Z
    omega
  left T h := A.pull (W := H.X) (fun t ht => H.left t fun j k => ht (j,k)) T (fun d => h d.1 d.2)
  middle T h := B.pull (W := H.Y) (fun t ht => H.middle t fun i k => ht (i,k)) T (fun d => h d.1 d.2)
  last T h := C.pull (W := H.Z) (fun t ht => H.last t fun i j => ht (i,j)) T (fun d => h d.1 d.2)
  xy l u := C.pair_mem (Function.uncurry (H.P l)) (H.xy l) u
  xz l v := B.pair_mem (Function.uncurry (H.Q l)) (H.xz l) v
  yz l w := A.pair_mem (Function.uncurry (H.R l)) (H.yz l) w
  cover := by
    rintro _ ⟨T,hT,rfl⟩
    obtain ⟨D,E,G,u,v,w,r,hx,hy,hz,rfl⟩ := H.cover T hT
    refine ⟨change x D,change x E,change x G,fun l => C.axis (u l),fun l => B.axis (v l),
      fun l => A.axis (w l),r,?_,?_,?_,?_⟩
    · exact fun j k => A.send (W := H.X) (T := D) (fun d => hx d.1 d.2) (j,k)
    · exact fun i k => B.send (W := H.Y) (T := E) (fun d => hy d.1 d.2) (i,k)
    · exact fun i j => C.send (W := H.Z) (T := G) (fun d => hz d.1 d.2) (i,j)
    · simp only [map_add,map_sum,map_smul]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
        (congrArg₂ (· + ·) rfl ?_) ?_) ?_) rfl
      · exact Finset.sum_congr rfl fun l _ => C.pair_map (Function.uncurry (H.P l)) (u l)
      · exact Finset.sum_congr rfl fun l _ => B.pair_map (Function.uncurry (H.Q l)) (v l)
      · exact Finset.sum_congr rfl fun l _ => A.pair_map (Function.uncurry (H.R l)) (w l)

private theorem changed_down (x : Params m n p → F) (U : Submodule F (Grid m n p → F))
    (h : IsLowerSet {i : Grid m n p | key i ∈ probePivots (coordinates x) U}) :
    IsLowerSet (indices (U.map (change x))) := by
  have eq : indices (U.map (change x)) = {i | key i ∈ probePivots (coordinates x) U} := by
    ext i
    change key i ∈ probePivots raw (U.map (change x)) ↔ key i ∈ probePivots (coordinates x) U
    rw [mem_probePivots,mem_probePivots]
    constructor
    · rintro ⟨⟨_,u,hu,rfl⟩,ne,earlier⟩
      exact ⟨⟨u,hu⟩,ne,earlier⟩
    · rintro ⟨u,ne,earlier⟩
      exact ⟨⟨change x u,u.val,u.property,rfl⟩,ne,earlier⟩
  rwa [eq]

/-- One product basis over `B` suffices for every augmented system and
all singleton tests. The three additional spaces per system are lifts with
constant complementary factors, so the same pivot theorem handles both tasks. -/
theorem common_band_basis [Finite J] [Nonempty (Grid m n p)] (B : Subfield F) [Infinite B]
    (S U : J → Submodule F (Grid m n p → F)) (H : ∀ j, Presentation (S j) (U j) q) :
    ∃ x : Params m n p → F, (∀ a, x a ∈ B) ∧ Function.Injective (change x) ∧
      (∀ j, IsLowerSet (indices ((U j).map (change x)))) ∧
      ∃ G : ∀ j, Presentation ((S j).map (change x)) ((U j).map (change x)) q,
        ∀ j, initial (G j).X ∧ initial (G j).Y ∧ initial (G j).Z := by
  let spaces : J × Fin 4 → Submodule F (Grid m n p → F)
    | (j,0) => U j
    | (j,1) => BandAxis.lift ex (H j).X
    | (j,2) => BandAxis.lift ey (H j).Y
    | (j,3) => BandAxis.lift ez (H j).Z
  obtain ⟨x,base,inj,d⟩ := common_pivots B spaces
  have down := fun k => changed_down x (spaces k) (d k)
  obtain ⟨⟨A⟩,⟨D⟩,⟨E⟩⟩ := actions inj
  refine ⟨x,base,inj,fun j => down (j,0),fun j => moved (H j) A D E,fun j => ?_⟩
  exact ⟨A.faithful inj (fun _ _ _ h => ⟨h,le_rfl,le_rfl⟩) (H j).X (down (j,1)),
    D.faithful inj (fun _ _ _ h => ⟨le_rfl,h,le_rfl⟩) (H j).Y (down (j,2)),
    E.faithful inj (fun _ _ _ h => ⟨le_rfl,le_rfl,h⟩) (H j).Z (down (j,3))⟩

#check common_band_basis
#print axioms common_band_basis
end SliceCore.Block.TensorBasis
