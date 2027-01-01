module

public import FaceSchurPair
public import FaceSchurChance
public import PachTripleTheorem

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open Orthant Orthant.SchurFrame Real Matrix Finset Spherical
variable {n m : ℕ} (T : FacetSimplex n)
local notation "ι" => Fin (n+2)
local notation "κ" => Fin (n+1)
local notation "τ" => Fin (m+2)

theorem schur_simplex {I : Finset ι} (hc : I.card ≤ n) (e : τ ≃ ↥(Iᶜ : Finset ι))
    (hn : ∀ i j, i ≠ j → T.u i ⬝ᵥ T.u j ≤ 0) :
    ∃ U : FacetSimplex m, (∀ i j, i ≠ j → U.dihedral i j ≤ π/2) ∧
      ∃ p : τ → ℝ, (∀ i, 0 < p i) ∧
        Spherical.gram (fun i => p i • T.projected I (T.u (e i))) = U.weights.covariance := by
  have hc' : I.card < n+2 := by omega
  obtain ⟨B,hB⟩ := T.residual_frame hc' e
  let r := fun i => T.projected I (T.u (e i))
  let p := fun i => (√(r i ⬝ᵥ r i))⁻¹
  have he (i) := mem_compl.mp (e i).property
  have hr (i) : 0 < r i ⬝ᵥ r i := T.projected_pos hc (he i)
  have hp (i) : 0 < p i := inv_pos.mpr (Real.sqrt_pos.mpr (hr i))
  let v := fun i => B *ᵥ (T.v (e i)-T.v (e 0))
  let u := fun i => p i • (B *ᵥ r i)
  let b := fun i => p i*(T.b (e i)-T.u (e i) ⬝ᵥ T.v (e 0))
  have hu (i j) : u i ⬝ᵥ u j = p i*(p j*(r i ⬝ᵥ r j)) := by
    unfold u
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,preserve_left (hB i)]
  have huv (i j) : u i ⬝ᵥ v j = p i*(T.u (e i) ⬝ᵥ T.v (e j)-T.u (e i) ⬝ᵥ T.v (e 0)) := by
    unfold u v
    rw [smul_dotProduct,smul_eq_mul,preserve_left (hB i),T.projected_pair _ (he j) (he 0),dotProduct_sub]
  have h₀ (i) : u i ⬝ᵥ u i = 1 := by
    rw [hu,← mul_assoc,← sq]
    unfold p
    rw [inv_pow,Real.sq_sqrt (hr i).le,inv_mul_cancel₀ (hr i).ne']
  have h₁ (i j) (h : i ≠ j) : u i ⬝ᵥ v j = b i := by
    rw [huv,T.on_facet _ _ (fun he' => h (e.injective (Subtype.ext he')))]
  have h₂ (i) : u i ⬝ᵥ v i < b i := by
    rw [huv]
    exact mul_lt_mul_of_pos_left (sub_lt_sub_right (T.strict _) _) (hp i)
  let U : FacetSimplex m := ⟨v,u,b,h₀,h₁,h₂⟩
  refine ⟨U,?_,p,hp,?_⟩
  · intro i j hij
    apply (U.dihedral_nonobtuse i j).mpr
    change u i ⬝ᵥ u j ≤ 0
    rw [hu]
    exact mul_nonpos_of_nonneg_of_nonpos (hp i).le (mul_nonpos_of_nonneg_of_nonpos (hp j).le
      (T.projected_nonpos hc' hn (he i) (he j) (fun h => hij (e.injective (Subtype.ext h)))))
  funext i j
  rw [U.gram,Spherical.gram,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  exact (hu i j).symm

end PachSelection.FacetSimplex
