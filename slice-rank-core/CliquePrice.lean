module

public import CliquePolynomial
public import JointCube
public import PairedExtension

@[expose] public section
noncomputable section
namespace SliceCore.Block.JointKernel.Clique
open Module Submodule MvPolynomial
variable {k σ I J O : Type} [Field k] [Fintype I] [Fintype J] {e t : ℕ}
local notation "P" => MvPolynomial σ k

private def readings {V : Type} [AddCommGroup V] [Module k V] (v : I → V) :
    Dual k V →ₗ[k] (I → k) where
  toFun l i := l (v i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype I] in
private theorem dual_injective (q : I → P) :
    Function.Injective (readings (k := k) (fun i =>
      (⟨q i,subset_span ⟨i,rfl⟩⟩ : span k (Set.range q)))) := by
  let D := span k (Set.range q)
  intro f g e
  apply LinearMap.ext
  rintro ⟨p,hp⟩
  apply Submodule.span_induction (p := fun x hx => f ⟨x,hx⟩ = g ⟨x,hx⟩) _ _ _ _ hp
  · rintro _ ⟨i,rfl⟩
    exact congrFun e i
  · exact (map_zero f).trans (map_zero g).symm
  · intro x y hx hy a b
    change f ((⟨x,hx⟩ : D) + ⟨y,hy⟩) = g ((⟨x,hx⟩ : D) + ⟨y,hy⟩)
    rw [map_add,map_add,a,b]
  intro c x hx a
  change f (c • (⟨x,hx⟩ : D)) = g (c • (⟨x,hx⟩ : D))
  rw [map_smul,map_smul,a]

/-- The coefficient space is realized as the image of the dual of the
entry span. Each column of this image factors through the dual of the
relation space, so the price hypothesis applies without changing fields. -/
theorem polynomial_necessity (ht : 0 < t) (y : Fin t → J → σ)
    (inj : Function.Injective (Function.uncurry y)) (A : J → Matrix O I k)
    (joint : ∀ v, (∀ j, (A j).mulVecLin v = 0) → v = 0)
    (price : Price (fun j => (A j).mulVecLin) e) (q : I → P) (nz : q ≠ 0)
    (kill : ∀ a x, ∑ j, X (y a j) * (∑ i, A j x i • q i) = 0) :
    let r := finrank k (span k (Set.range q))
    r ≤ Fintype.card I ∧ 0 < count t r ∧ r ≤ count t r + e := by
  let D := span k (Set.range q)
  have fin : FiniteDimensional k D := Module.Finite.span_of_finite k (Set.finite_range _)
  let v : I → D := fun i => ⟨q i,subset_span ⟨i,rfl⟩⟩
  let L := readings (k := k) v
  let R := relations y D
  let f : O → R := fun x => ⟨fun j => ∑ i, A j x i • q i,
    fun j => D.sum_mem (fun i _ => D.smul_mem _ (v i).property), fun a => kill a x⟩
  let G := readings (k := k) f
  have dl : finrank k L.range = finrank k D :=
    (LinearMap.finrank_range_of_inj (dual_injective q)).trans Subspace.dual_finrank_eq
  have dg : finrank k G.range ≤ count t (finrank k D) := G.finrank_range_le.trans
    (Subspace.dual_finrank_eq.le.trans (polynomial_bound ht y inj D))
  have sub (j : J) : L.range.map (A j).mulVecLin ≤ G.range := by
    rintro _ ⟨_,⟨l,rfl⟩,rfl⟩
    let p : R →ₗ[k] D := {
      toFun w := ⟨w.val j,w.property.1 j⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    refine ⟨l.comp p, ?_⟩
    funext x
    change l (p (f x)) = ∑ i, A j x i * l (v i)
    have eq : p (f x) = ∑ i, A j x i • v i := by
      apply Subtype.ext
      change ∑ i, A j x i • q i = D.subtype (∑ i, A j x i • v i)
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => (map_smul D.subtype (A j x i) (v i)).symm
    rw [eq,map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul l _ _
  have pr := price L.range G.range sub
  rw [dl] at pr
  refine ⟨finrank_range_le_card q, ?_, pr.trans (Nat.add_le_add_right dg _)⟩
  by_contra! h
  have bot := G.range.eq_bot_iff.mp (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero
    (dg.trans h)))
  apply nz
  funext i
  by_contra ne
  obtain ⟨l,hl⟩ := Projective.exists_dual_ne_zero k (show v i ≠ 0 from
    fun eq => ne (congrArg Subtype.val eq))
  exact hl (congrFun (joint (L l) fun j => bot _ (sub j ⟨_,⟨l,rfl⟩,rfl⟩)) i)

#check polynomial_necessity
#print axioms polynomial_necessity
end SliceCore.Block.JointKernel.Clique
