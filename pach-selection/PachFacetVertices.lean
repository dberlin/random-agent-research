module

public import PachFacetSimplex

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex

open Finset Real
variable {n : ℕ}
local notation "ι" => Fin (n+2)
local notation "E" => Fin (n+1) → ℝ

/-- Solve for a normal with unit increase along every edge issuing from `i`.
The differences form a basis by affine independence and dimension. -/
lemma unit_increase {v : ι → Fin (n+1) → ℝ} (ha : AffineIndependent ℝ v) (i : ι) :
    ∃ z : E, ∀ j, j ≠ i → (v j - v i) ⬝ᵥ z = 1 := by
  let J := {j : ι // j ≠ i}
  let d : J → Fin (n+1) → ℝ := fun j => v j.val - v i
  have hc : Fintype.card J = n+1 := by
    change Fintype.card {j : ι // ¬j = i} = n+1
    rw [Fintype.card_subtype_compl (fun j => j = i)]
    simp
  have hlin : LinearIndependent ℝ d := (affineIndependent_iff_linearIndependent_vsub ℝ v i).mp ha
  have hsp := hlin.span_eq_top_of_card_eq_finrank' (by simp [hc])
  let L : (E) →ₗ[ℝ] (J → ℝ) :=
    { toFun := fun x j => d j ⬝ᵥ x
      map_add' := by intro x y; funext j; exact dotProduct_add _ _ _
      map_smul' := by intro c x; funext j; exact dotProduct_smul _ _ _ }
  have hinj : Function.Injective L := by
    intro x y h
    have hxy : x - y ∈ Submodule.span ℝ (Set.range d) := hsp.symm ▸ Submodule.mem_top
    apply sub_eq_zero.mp
    apply dotProduct_self_eq_zero.mp
    have he : ∀ z ∈ Submodule.span ℝ (Set.range d), z ⬝ᵥ (x-y) = 0 := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨j, rfl⟩ := hz
        rw [dotProduct_sub]
        exact sub_eq_zero.mpr (congrFun h j)
      | zero => exact zero_dotProduct _
      | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
      | smul c x _ hx => rw [smul_dotProduct, hx, smul_zero]
    exact he _ hxy
  have hsur : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hc])).mp hinj
  obtain ⟨z, hz⟩ := hsur (fun _ => 1)
  exact ⟨z, fun j hj => congrFun hz ⟨j,hj⟩⟩

/-- Every full-dimensional labelled simplex admits the supporting data used
in the angle comparison. No normalization or ambient positioning is needed. -/
theorem of_vertices {v : ι → Fin (n+1) → ℝ} (ha : AffineIndependent ℝ v) :
    ∃ T : FacetSimplex n, T.v = v := by
  choose z hz using unit_increase ha
  have hn (i : ι) : z i ≠ 0 := by
    obtain ⟨j, hj⟩ := exists_ne i
    intro he
    have h := hz i j hj
    rw [he, dotProduct_zero] at h
    exact zero_ne_one h
  have hp (i : ι) : 0 < z i ⬝ᵥ z i := lt_of_le_of_ne
    (sum_nonneg fun _ _ => mul_self_nonneg _) (Ne.symm (mt dotProduct_self_eq_zero.mp (hn i)))
  let r (i : ι) := √(z i ⬝ᵥ z i)
  have hr (i : ι) : 0 < r i := sqrt_pos.mpr (hp i)
  let u (i : ι) := (r i)⁻¹ • z i
  let b (i : ι) := u i ⬝ᵥ v i + (r i)⁻¹
  refine ⟨⟨v, u, b, ?_, ?_, ?_⟩, rfl⟩
  · intro i
    unfold u
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
      inv_pow, show r i ^ 2 = z i ⬝ᵥ z i from sq_sqrt (hp i).le, inv_mul_cancel₀ (hp i).ne']
  · intro i j hij
    have h := hz i j hij.symm
    rw [sub_dotProduct, dotProduct_comm (v j), dotProduct_comm (v i)] at h
    unfold b u
    rw [smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    linarith only [congrArg (fun x => (r i)⁻¹ * x) h]
  · intro i
    exact lt_add_of_pos_right _ (inv_pos.mpr (hr i))

end PachSelection.FacetSimplex
