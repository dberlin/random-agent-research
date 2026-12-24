module

public import BandProbe
public import CurvedProbe

@[expose] public section
noncomputable section
namespace SliceCore.Block.TensorBasis
open Classical Module Band
variable {F : Type} [Field F] {m n p q : ℕ}
  {S U : Submodule F (Grid m n p → F)}
  {X : Submodule F (Fin m → F)} {Y : Submodule F (Fin n → F)} {Z : Submodule F (Fin p → F)}

/-- The raw coordinates touched by at least one singleton pivot. -/
def slabs (A : AxisCut X) (B : AxisCut Y) (C : AxisCut Z) (D : Finset (Grid m n p)) :=
  D.filter fun i => i ∉ Set.range (retained A B C)

/-- On every initial rectangle a corrected coordinate agrees with its raw
value if the singleton pivot slabs vanish. The pivots need not be consecutive. -/
private theorem out_agrees (A : AxisCut X) (B : AxisCut Y) (C : AxisCut Z)
    (T : Grid m n p → F) (i : Grid A.size B.size C.size)
    (zero : ∀ j ≤ retained A B C i, j ∉ Set.range (retained A B C) → T j = 0) :
    tripleMap A.out B.out C.out T i = T (retained A B C i) := by
  let f := T ∘ retained A B C
  let E := tripleMap A.ext B.ext C.ext f
  have h := out_zero A B C (T - E) i fun j hj => by
    apply sub_eq_zero.mpr
    by_cases keep : j ∈ Set.range (retained A B C)
    · obtain ⟨u,rfl⟩ := keep
      exact (tripleMap_ext_keep A B C f u.1 u.2.1 u.2.2).symm
    rw [zero j hj keep]
    apply Eq.symm
    apply tripleMap_ext_off
    rintro ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩⟩
    exact keep ⟨(x,y,z),Prod.ext hx (Prod.ext hy hz)⟩
  rw [map_sub, Pi.sub_apply, sub_eq_zero] at h
  exact h.trans (congrFun (tripleMap_out_ext A B C f) i)

/-- A conditional rank bound for arbitrary portions, not just triangular bands.
A raw slab entry costs one scalar. Every remaining pair generator is charged
only the number of distinct positions of its free axis in the portion. -/
theorem Presentation.portion_rank (H : Presentation S U q)
    (A : AxisCut H.X) (B : AxisCut H.Y) (C : AxisCut H.Z)
    (D : Finset (Grid m n p)) (W : Submodule F (Grid m n p → F)) (sub : W ≤ U)
    (earlier : ∀ T ∈ W, ∀ i ∈ D, ∀ j ≤ i, j ∉ D → T j = 0) :
    finrank F (W.map (readPart D)) ≤ (slabs A B C D).card +
      (H.d * (D.image fun i => i.2.2).card + (H.h₁ * (D.image fun i => i.2.1).card +
      (H.h₂ * (D.image Prod.fst).card + H.g))) := by
  let E := slabs A B C D
  let K := Finset.univ.filter fun i => retained A B C i ∈ D
  let dx := D.image Prod.fst
  let dy := D.image fun i => i.2.1
  let dz := D.image fun i => i.2.2
  have inside (i : ↥K) : retained A B C i.val ∈ D := (Finset.mem_filter.mp i.property).2
  let x (i : ↥K) : ↥dx := ⟨A.keep i.val.1,Finset.mem_image.mpr ⟨_,inside i,rfl⟩⟩
  let y (i : ↥K) : ↥dy := ⟨B.keep i.val.2.1,Finset.mem_image.mpr ⟨_,inside i,rfl⟩⟩
  let z (i : ↥K) : ↥dz := ⟨C.keep i.val.2.2,Finset.mem_image.mpr ⟨_,inside i,rfl⟩⟩
  let obs := (readPart (F := F) D).domRestrict W
  let test := ((readPart E).prod ((readPart K).comp (tripleMap A.out B.out C.out))).domRestrict W
  have ker : LinearMap.ker test ≤ LinearMap.ker obs := by
    intro T ht
    have eq := LinearMap.mem_ker.mp ht
    have ex (j) (hj : j ∈ E) : T.val j = 0 := congrFun (congrArg Prod.fst eq) ⟨j,hj⟩
    apply LinearMap.mem_ker.mpr
    funext i
    change T.val i.val = 0
    by_cases h : i.val ∈ Set.range (retained A B C)
    · obtain ⟨u,hu⟩ := h
      have mem : u ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu.symm ▸ i.property⟩
      have h0 : tripleMap A.out B.out C.out T.val u = 0 := congrFun (congrArg Prod.snd eq) ⟨u,mem⟩
      rw [← hu, ← out_agrees A B C T.val u]
      · exact h0
      intro j hj off
      by_cases hd : j ∈ D
      · exact ex j (Finset.mem_filter.mpr ⟨hd,off⟩)
      exact earlier _ T.property _ i.property j (hu ▸ hj) hd
    exact ex i.val (Finset.mem_filter.mpr ⟨i.property,h⟩)
  have rank : finrank F (W.map (readPart D)) ≤ finrank F (LinearMap.range test) := by
    rw [← LinearMap.range_domRestrict]
    have := Submodule.finrank_mono ker
    have first := obs.finrank_range_add_finrank_ker
    have second := test.finrank_range_add_finrank_ker
    change finrank F (LinearMap.range obs) ≤ _
    omega
  obtain ⟨P,Q,R,G,expand,_⟩ := H.projected A B C
  let L : ((↥E → F) × (Fin H.d → ↥dz → F) × (Fin H.h₁ → ↥dy → F) ×
      (Fin H.h₂ → ↥dx → F) × (Fin H.g → F)) →ₗ[F] (↥K → F) :=
    { toFun := fun t i => (∑ l, P l i.val.1 i.val.2.1 * t.2.1 l (z i)) +
        (∑ l, Q l i.val.1 i.val.2.2 * t.2.2.1 l (y i)) +
        (∑ l, R l i.val.2.1 i.val.2.2 * t.2.2.2.1 l (x i)) +
        ∑ l, G l i.val.1 i.val.2.1 i.val.2.2 * t.2.2.2.2 l
      map_add' := by intros; funext i; simp [mul_add, Finset.sum_add_distrib]; ac_rfl
      map_smul' := by
        intro a t
        funext i
        simp [smul_eq_mul, mul_add, Finset.mul_sum, mul_left_comm a] }
  let M := (LinearMap.fst F (↥E → F) _).prod L
  have cover : LinearMap.range test ≤ LinearMap.range M := by
    rintro _ ⟨T,rfl⟩
    obtain ⟨u,v,w,r,eq⟩ := expand T.val (sub T.property)
    let data := (readPart E T.val, fun l (k : ↥dz) => C.ext (u l) k.val,
      fun l (j : ↥dy) => B.ext (v l) j.val, fun l (i : ↥dx) => A.ext (w l) i.val, r)
    refine ⟨data, Prod.ext rfl ?_⟩
    funext i
    change L data i = tripleMap A.out B.out C.out T.val (i.val.1,i.val.2.1,i.val.2.2)
    rw [eq]
    simp only [L,data,LinearMap.coe_mk,AddHom.coe_mk,x,y,z,A.at_keep,B.at_keep,C.at_keep]
  refine rank.trans ((Submodule.finrank_mono cover).trans (M.finrank_range_le.trans ?_))
  simp only [finrank_prod,finrank_pi,finrank_pi_fintype,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,Fintype.card_coe,smul_eq_mul]
  exact le_rfl

/-- Compress a family of tensor observations with unrelated singleton spaces.
A missing predecessor entry must be in a portion already recovered. -/
theorem tensor_portions {I J : Type} [PartialOrder I] [Fintype I] [Fintype J]
    (B : Subfield F) [Infinite B] (S U : J → Submodule F (Grid m n p → F))
    (H : ∀ j, Presentation (S j) (U j) q)
    (a : ∀ j, AxisCut (H j).X) (b : ∀ j, AxisCut (H j).Y) (c : ∀ j, AxisCut (H j).Z)
    (D : I → Finset (Grid m n p)) (need : J → Set I) (lower : ∀ j, IsLowerSet (need j))
    (order : ∀ i, ∀ u ∈ D i, ∀ v ≤ u, v ∉ D i → ∃ k < i, v ∈ D k)
    (cost : I → ℕ) (price : ∀ i j, i ∈ need j →
      (slabs (a j) (b j) (c j) (D i)).card +
        ((H j).d * ((D i).image fun t => t.2.2).card +
        ((H j).h₁ * ((D i).image fun t => t.2.1).card +
        ((H j).h₂ * ((D i).image Prod.fst).card + (H j).g))) ≤ cost i) :
    ∃ P : (Grid m n p → F) →ₗ[F] ((Σ i, Fin (cost i)) → F),
      (∀ j T, T ∈ U j → P T = 0 → ∀ i ∈ need j, ∀ u ∈ D i, T u = 0) ∧
      (∀ T : Grid m n p → F, (∀ x, T x ∈ B) → ∀ i, P T i ∈ B) ∧
      Fintype.card (Σ i, Fin (cost i)) = ∑ i, cost i := by
  apply conditional_probe B U D need lower cost
  intro i j hi
  refine le_trans ((H j).portion_rank (a j) (b j) (c j) (D i) _ (fun _ h => h.1) ?_)
    (price i j hi)
  intro T hT u hu v le outside
  obtain ⟨k,hk,hv⟩ := order i u hu v le outside
  exact hT.2 k hk v hv

#check tensor_portions
#print axioms tensor_portions
#check Presentation.portion_rank
#print axioms Presentation.portion_rank
end SliceCore.Block.TensorBasis
