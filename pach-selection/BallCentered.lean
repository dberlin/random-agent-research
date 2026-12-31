module

public import BallEnergy

@[expose] public section
noncomputable section
namespace PachSelection.BallSection
open ApexSection MeasureTheory Finset Submodule Matrix
open scoped RealInnerProductSpace
variable {m : ℕ} {v : Tuple m}

lemma constant_inner_zero (hv : 0 < volume.real (simplex v)) (x : V m)
    (h : ∀ i j, ⟪x,v i⟫ = ⟪x,v j⟫) : x = 0 := by
  let a : Fin (m+1) → ℝ := Fin.cons (-⟪x,v 0⟫) (fun t => x t)
  have e : ballAugment v *ᵥ a = 0 := by
    funext i
    rw [mulVec,dotProduct,Fin.sum_univ_succ]
    simp only [a,ballAugment_zero,Fin.cons_zero,one_mul,ballAugment_succ,Fin.cons_succ,Pi.zero_apply]
    have hi := h i 0
    rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct] at hi
    exact neg_add_eq_zero.mpr hi.symm
  have za : a = 0 := by
    by_contra ne
    exact det_nonzero hv (exists_mulVec_eq_zero_iff.mp ⟨a,ne,e⟩)
  ext t
  exact congrFun za t.succ

lemma Symmetric.centroid (h : Symmetric v) (hv : 0 < volume.real (simplex v)) : ∑ a, v a = 0 := by
  apply constant_inner_zero hv
  intro i j
  have fixed_sum : (line v i j)ᗮ.reflection (∑ a, v a) = ∑ a, v a := by
    calc
      _ = (line v i j)ᗮ.reflection (∑ a, v (Equiv.swap i j a)) := by rw [Equiv.sum_comp]
      _ = ∑ a, v a := by rw [map_sum]; exact sum_congr rfl fun a _ => (h i j a).symm
  have fixed_vertex : (line v i j)ᗮ.reflection (v j) = v i := by
    simpa only [opposite,Equiv.swap_apply_left] using (h i j i).symm
  have e := (line v i j)ᗮ.reflection.inner_map_map (∑ a, v a) (v j)
  rwa [fixed_sum,fixed_vertex] at e

lemma Symmetric.row (h : Symmetric v) (i j k : Fin (m+1)) (hj : i ≠ j) (hk : i ≠ k) :
    dist (v i) (v j) = dist (v i) (v k) := by
  calc
    _ = dist (opposite v j k i) (opposite v j k j) := congrArg₂ dist (h j k i) (h j k j)
    _ = _ := by rw [opposite,opposite,Equiv.swap_apply_of_ne_of_ne hj hk,
      Equiv.swap_apply_left,LinearIsometryEquiv.dist_map]

lemma Symmetric.uniform (h : Symmetric v) {a b c d : Fin (m+1)} (hab : a ≠ b) (hcd : c ≠ d) :
    dist (v a) (v b) = dist (v c) (v d) := by
  by_cases e : a = c
  · subst c; exact h.row _ _ _ hab hcd
  rw [h.row _ _ _ hab e,dist_comm,h.row _ _ _ (Ne.symm e) hcd]

lemma Symmetric.regular (h : Symmetric v) (hv : 0 < volume.real (simplex v)) : Regular v := by
  refine ⟨h.centroid hv,?_⟩
  by_cases e : ∃ a b : Fin (m+1), a ≠ b
  · obtain ⟨a,b,hab⟩ := e
    refine ⟨dist (v a) (v b)^2,pow_pos (dist_pos.mpr ((injective hv).ne hab)) _,?_⟩
    exact fun i j hij => congrArg (· ^ 2) (h.uniform hij hab)
  exact ⟨1,one_pos,fun a b hab => (e ⟨a,b,hab⟩).elim⟩

end PachSelection.BallSection
