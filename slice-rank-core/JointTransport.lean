module

public import JointAugment

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint
open Classical Finset

variable {m t : ℕ} {V K : Type} [Fintype V] [Field K]
  {P : Sketch (univ : Finset (Fin m)) V K}

private def localTables (D : Finset (Fin m)) : Submodule K (Table (Fin m) V K) where
  carrier := {u | On D u}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := fun hu hv x y e => congrArg₂ (· + ·) (hu x y e) (hv x y e)
  smul_mem' := fun c _ hu x y e => congrArg (c * ·) (hu x y e)

/-- Global injectivity forces surjectivity on each local multiplier space.
Multiply by the constant one on its complement before using injectivity. -/
theorem local_onto (inj : Function.Injective (P.act univ)) (D : Finset (Fin m))
    (v : Table (Fin m) V K) (hv : On D v) : ∃ u, On D u ∧ P.act D u = v := by
  let W : Submodule K (Table (Fin m) V K) := localTables D
  let A : W →ₗ[K] W := (P.act D).restrict (show ∀ u ∈ W, P.act D u ∈ W from
    fun _ h => P.localize (subset_univ D) h)
  have mono : Function.Injective A := by
    intro u w h
    have eq : P.act D u.val = P.act D w.val := congrArg Subtype.val h
    have split (v : W) := P.split (f:=1) (g:=v.val) (subset_univ D) (fun _ _ _ => rfl) v.property
    have same := split u
    rw [eq, ← split w, one_mul, one_mul] at same
    exact Subtype.ext (inj same)
  obtain ⟨u,hu⟩ := LinearMap.injective_iff_surjective.mp mono ⟨v,hv⟩
  exact ⟨u.val,u.property,congrArg Subtype.val hu⟩

/-- The image includes every free multiplier, not just the transported ones. -/
theorem space_image (inj : Function.Injective (P.act univ))
    (G : System (univ : Finset (Fin m)) V K t) :
    G.space.map (P.act univ) = (P.image G).space := by
  apply le_antisymm
  · rintro _ ⟨v,hv,rfl⟩
    exact P.map_mem G hv
  intro f hf
  obtain ⟨v,hv,rfl⟩ := ((P.image G).mem _).mp hf
  choose u hu eq using fun j => local_onto inj (G.D j) (v j) (hv j)
  refine ⟨_,(G.mem _).mpr ⟨u,hu,rfl⟩,?_⟩
  rw [map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [P.split (G.sub j) (G.depends j) (hu j),eq]
  rfl

/-- Adjoining the target commutes with an invertible change of coordinates. -/
theorem augmented_image (inj : Function.Injective (P.act univ))
    (G : System (univ : Finset (Fin m)) V K t) (u : Table (Fin m) V K) :
    (G.pencil u (on_univ u)).space.map (P.act univ) =
      ((P.image G).pencil (P.act univ u) (on_univ _)).space := by
  rw [pencil_space, Submodule.map_sup, space_image inj, Submodule.map_span,
    Set.image_singleton, pencil_space]

#check local_onto
#print axioms local_onto
#check space_image
#print axioms space_image
#check augmented_image
#print axioms augmented_image
end SliceCore.Block.Joint
