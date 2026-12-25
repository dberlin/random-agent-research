module

public import CliqueLaplace

@[expose] public section
noncomputable section
namespace SliceCore.Block.JointKernel.Clique
open Finset Finset.Colex Module Submodule MvPolynomial
variable {k : Type} [Field k] {n t r : ℕ}

/-- Realize a family on the finite alphabet indexing the columns. -/
def restrictLevel (n t : ℕ) (A : Family) : Finset (Level n t) :=
  univ.filter fun s => s.val.image Fin.val ∈ A

private theorem restrict_card {A : Family} (a : IsInitSeg A t) (h : #A ≤ n.choose t) :
    #(restrictLevel n t A) = #A := by
  apply card_bij (fun s _ => s.val.image Fin.val)
  · exact fun _ hs => (mem_filter.mp hs).2
  · exact fun _ _ _ _ e => Subtype.ext (image_injective Fin.val_injective e)
  intro s hs
  have sub : s ⊆ (univ : Finset (Fin n)).image Fin.val := fun i hi =>
    mem_image.mpr ⟨⟨i,mem_range.mp ((mem_powersetCard.mp (inside a h hs)).1 hi)⟩,mem_univ _,rfl⟩
  obtain ⟨u,us,rfl⟩ := subset_image_iff.mp sub
  have sz := a.1 hs
  rw [card_image_of_injective _ Fin.val_injective] at sz
  exact ⟨⟨u,mem_powersetCard.mpr ⟨us,sz⟩⟩,mem_filter.mpr ⟨mem_univ _,hs⟩,rfl⟩

def minorSpace (k : Type) [Field k] (n t r : ℕ) : Submodule k (MvPolynomial (Fin t × Fin n) k) :=
  span k (Set.range fun s : ↥(restrictLevel n t (first t r)) => minor k s.val)

instance finite_minorSpace (k : Type) [Field k] (n t r : ℕ) :
    FiniteDimensional k (minorSpace k n t r) := Module.Finite.span_of_finite k (Set.finite_range _)

/-- The first `r` maximal minors in colex order attain the polynomial
bound. The independent relations are the Laplace expansions on cliques. -/
theorem polynomial_sharp (k : Type) [Field k] (ht : 0 < t) (h : r ≤ n.choose t) :
    finrank k (minorSpace k n t r) = r ∧
    finrank k (relations Prod.mk (minorSpace k n t r)) = count t r := by
  let A := restrictLevel n t (first t r)
  let B := restrictLevel n (t+1) (cliques t (first t r))
  obtain ⟨a,ha⟩ := first_spec ht r
  have dim : finrank k (minorSpace k n t r) = r := by
    have li := (minor_li k n t).comp (fun s : A => s.val) Subtype.val_injective
    exact (finrank_span_eq_card li).trans ((Fintype.card_coe A).trans
      ((restrict_card a (ha.le.trans h)).trans ha))
  refine ⟨dim,le_antisymm ?_ ?_⟩
  · exact (polynomial_bound ht Prod.mk (fun _ _ h => h) (minorSpace k n t r)).trans
      (congrArg (count t) dim).le
  have cb : #B = count t r := restrict_card (initial_cliques ht a)
    ((count_mono ht h).trans (count_choose ht n).le)
  have sub : span k (Set.range (fun s : B => laplace k s.val)) ≤
      relations Prod.mk (minorSpace k n t r) := by
    apply span_le.mpr
    rintro _ ⟨s,rfl⟩
    refine ⟨fun j => ?_, laplace_zero s.val⟩
    apply Submodule.sum_mem
    intro i _
    split
    · have faces := ((mem_cliques ht).mp (mem_filter.mp s.property).2).2
      have hi : face s.val i ∈ A := by
        apply mem_filter.mpr
        refine ⟨mem_univ _, ?_⟩
        change (s.val.val.erase (slot s.val i)).image Fin.val ∈ first t r
        rw [image_erase Fin.val_injective]
        exact faces _ (mem_image_of_mem _ (slot_mem s.val i))
      have mem : minor k (face s.val i) ∈ minorSpace k n t r := subset_span ⟨⟨_,hi⟩,rfl⟩
      have m := (minorSpace k n t r).smul_mem ((-1 : k)^i.val) mem
      simpa only [smul_eq_C_mul,map_pow,map_neg,map_one] using m
    exact zero_mem _
  have li := (laplace_li k n t).comp (fun s : B => s.val) Subtype.val_injective
  exact ((finrank_span_eq_card li).trans ((Fintype.card_coe B).trans cb)).ge.trans (finrank_mono sub)

#check polynomial_sharp
#print axioms polynomial_sharp
end SliceCore.Block.JointKernel.Clique
