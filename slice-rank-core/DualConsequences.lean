module
public import JointRatio
public import PairTests
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section
noncomputable section
namespace SliceCore.Block
open Classical Module Submodule
namespace JointKernel
variable {F V Z J : Type} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup Z] [Module F Z] [FiniteDimensional F V] [FiniteDimensional F Z]

/-- Annihilators exchange the two sides of a compression without changing its cost. -/
theorem compression_transpose (T : J → V →ₗ[F] Z) (n : ℕ) :
    Compression (fun j => (T j).dualMap) n ↔ Compression T n := by
  constructor
  · rintro ⟨U,B,sub,rfl⟩
    refine ⟨B.dualCoannihilator,U.dualCoannihilator,?_,?_⟩
    · rintro j _ ⟨v,hv,rfl⟩
      exact (mem_dualCoannihilator _).mpr fun φ hφ =>
        (mem_dualCoannihilator v).mp hv _ (sub j ⟨φ,hφ,rfl⟩)
    rw [Subspace.dual_finrank_eq]
    have := Subspace.finrank_add_finrank_dualCoannihilator_eq U
    have := Subspace.finrank_add_finrank_dualCoannihilator_eq B
    omega
  · rintro ⟨U,B,sub,rfl⟩
    refine ⟨B.dualAnnihilator,U.dualAnnihilator,?_,?_⟩
    · rintro j _ ⟨φ,hφ,rfl⟩
      exact (mem_dualAnnihilator _).mpr fun v hv =>
        (mem_dualAnnihilator φ).mp hφ _ (sub j ⟨v,hv,rfl⟩)
    rw [Subspace.dual_finrank_eq]
    have := Subspace.finrank_add_finrank_dualAnnihilator_eq U
    have := Subspace.finrank_add_finrank_dualAnnihilator_eq B
    omega

theorem ncRank_transpose (T : J → V →ₗ[F] Z) : ncRank (fun j => (T j).dualMap) = ncRank T := by
  exact le_antisymm ((ncRank_min _).2 ((compression_transpose T _).mpr (ncRank_min T).1))
    ((ncRank_min T).2 ((compression_transpose T _).mp (ncRank_min _).1))

#check ncRank_transpose
#print axioms ncRank_transpose
end JointKernel

namespace PairTests
variable {I V F : Type} [Field F] [Infinite F] [Fintype V] {A : Finset I} {t : ℕ} {p q : I}

theorem annihilator_span (e : V → V → I → V) (hp : ∀ x y, e x y p = x) (hq : ∀ x y, e x y q = y)
    (G : System A V F t) (axes : A = {p,q}) :
    span F {f | Test G e f} = (G.space.map (readGrid e)).dualAnnihilator := by
  let H := span F {f | Test G e f}
  let W := G.space.map (readGrid e)
  have sub : H ≤ W.dualAnnihilator := by
    apply span_le.mpr
    intro f hf
    apply (mem_dualAnnihilator _).mpr
    rintro _ ⟨M,hM,rfl⟩
    exact hf.1 M hM
  have back : H.dualCoannihilator ≤ W := by
    intro M hM
    cases isEmpty_or_nonempty V with
    | inl empty => rw [Subsingleton.elim M 0]; exact W.zero_mem
    | inr nonempty =>
      let T : Table I V F := fun z => M (z p) (z q)
      have eq : readGrid e T = M := by
        funext x y
        change M (e x y p) (e x y q) = M x y
        rw [hp,hq]
      have onT : On A T := by
        rw [axes]
        intro x y h
        exact congrArg₂ M (h p (by simp)) (h q (by simp))
      by_cases ht : T ∈ G.space
      · exact ⟨T,ht,eq⟩
      obtain ⟨f,hf,nz⟩ := separates e hp hq G axes T onT ht
      rw [eq] at nz
      exact False.elim (nz ((mem_dualCoannihilator M).mp hM f (subset_span hf)))
  apply eq_of_le_of_finrank_le sub
  have := finrank_mono back
  have := Subspace.finrank_add_finrank_dualCoannihilator_eq H
  have := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  change finrank F W.dualAnnihilator ≤ finrank F H
  omega

#check annihilator_span
#print axioms annihilator_span
end PairTests
end SliceCore.Block
