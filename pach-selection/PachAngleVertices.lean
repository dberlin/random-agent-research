module

public import PachFacetVertices

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex

open Finset
variable {n : ℕ} (T : FacetSimplex n)
local notation "ι" => Fin (n+2)

/-- Strict supporting heights imply affine independence of the vertices. -/
lemma affineIndependent : AffineIndependent ℝ T.v := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ T.v 0, Fintype.linearIndependent_iff]
  intro g hg i
  change (∑ j : {j : ι // j ≠ 0}, g j • (T.v j.val - T.v 0)) = 0 at hg
  have h := congrArg (fun x => T.u i.val ⬝ᵥ x) hg
  rw [dotProduct_sum, sum_eq_single_of_mem i (mem_univ i), dotProduct_zero] at h
  · rw [dotProduct_smul, dotProduct_sub, T.on_facet _ _ i.property, ← neg_sub,
      smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_right (neg_ne_zero.mpr (T.height_pos i.val).ne')
  · intro j _ hij
    have hne : i.val ≠ j.val := fun h => hij (Subtype.ext h.symm)
    rw [dotProduct_smul, dotProduct_sub, T.on_facet _ _ hne, T.on_facet _ _ i.property,
      sub_self, smul_zero]

lemma side_pair (i j : ι) (hij : i ≠ j) : T.u i ⬝ᵥ (T.v j - T.v i) = T.height i := by
  rw [dotProduct_sub, T.on_facet i j hij]
  rfl

/-- The outward normal is unique, so no choice of supporting data can
change any of the angles measured on the same labelled vertices. -/
lemma normals_unique {U : FacetSimplex n} (h : T.v = U.v) (i : ι) : T.u i = U.u i := by
  have he : U.height i • T.u i = T.height i • U.u i := by
    apply sub_eq_zero.mp
    apply T.edges_separate i
    intro j
    by_cases hij : i = j
    · subst j; simp
    rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_comm _ (T.u i),
      dotProduct_comm _ (U.u i), ← neg_sub (T.v j) (T.v i), dotProduct_neg, dotProduct_neg,
      T.side_pair i j hij, h, U.side_pair i j hij, smul_eq_mul, smul_eq_mul]
    ring
  have hh : U.height i = T.height i := by
    have hs := congrArg (fun x => x ⬝ᵥ x) he
    simp only [smul_dotProduct, dotProduct_smul, T.unit, U.unit, smul_eq_mul, mul_one] at hs
    exact (sq_eq_sq₀ (U.height_pos i).le (T.height_pos i).le).mp (by rw [sq,sq]; exact hs)
  rw [hh] at he
  exact smul_right_injective _ (T.height_pos i).ne' he

/-- Labelled simplices with outward supports are precisely full-dimensional
vertex lists, not a relaxation of the geometric optimization domain. -/
theorem vertices_bijective (n : ℕ) :
    Function.Bijective (fun T : FacetSimplex n =>
      (⟨T.v,T.affineIndependent⟩ : {v : Fin (n+2) → Fin (n+1) → ℝ // AffineIndependent ℝ v})) := by
  constructor
  · intro S U h
    have hv : S.v = U.v := congrArg Subtype.val h
    have hu : S.u = U.u := funext (S.normals_unique hv)
    have hb : S.b = U.b := by
      funext i
      obtain ⟨j,hj⟩ := exists_ne i
      rw [← S.on_facet i j hj.symm, hv, hu, U.on_facet i j hj.symm]
    cases S
    cases U
    simp only at hv hu hb
    subst_vars
    rfl
  · intro v
    obtain ⟨S,h⟩ := of_vertices v.property
    exact ⟨S, Subtype.ext h⟩

end PachSelection.FacetSimplex
