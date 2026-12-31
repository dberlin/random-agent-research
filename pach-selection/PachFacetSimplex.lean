module

public import PachFacetSmall

@[expose] public section
noncomputable section
namespace PachSelection

open Finset Orthant

/-- A labelled Euclidean simplex with its outward unit supporting normals.
`u i` belongs to the facet opposite `v i`. The height inequality is strict,
so none of the vertices belongs to its opposite supporting hyperplane. -/
structure FacetSimplex (n : ℕ) where
  v : Fin (n+2) → Fin (n+1) → ℝ
  u : Fin (n+2) → Fin (n+1) → ℝ
  b : Fin (n+2) → ℝ
  unit : ∀ i, u i ⬝ᵥ u i = 1
  on_facet : ∀ i j, i ≠ j → u i ⬝ᵥ v j = b i
  strict : ∀ i, u i ⬝ᵥ v i < b i

namespace FacetSimplex
variable {n : ℕ} (T : FacetSimplex n)
local notation "ι" => Fin (n+2)
local notation "E" => Fin (n+1) → ℝ

def height (i : ι) := T.b i - T.u i ⬝ᵥ T.v i

lemma height_pos (i : ι) : 0 < T.height i := sub_pos.mpr (T.strict i)

lemma pairing (i j : ι) : T.u i ⬝ᵥ T.v j = T.b i - (if i = j then T.height i else 0) := by
  by_cases h : i = j
  · subst j; simp [height]
  · simp [h, T.on_facet i j h]

/-- Duality between the facet normals and the edges out of any vertex. -/
lemma normal_edge (k i j : ι) (hi : i ≠ k) :
    T.u i ⬝ᵥ (T.v k - T.v j) = if i = j then T.height i else 0 := by
  rw [dotProduct_sub, T.on_facet i k hi, T.pairing, sub_sub_cancel]

lemma dual_separates {m : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    (hc : Fintype.card J = m) (a b : J → Fin m → ℝ) (h : J → ℝ)
    (hp : ∀ i, 0 < h i) (he : ∀ i j, a i ⬝ᵥ b j = if i = j then h i else 0)
    (z : Fin m → ℝ) (hz : ∀ i, a i ⬝ᵥ z = 0) : z = 0 := by
  let L : (Fin m → ℝ) →ₗ[ℝ] (J → ℝ) :=
    { toFun := fun x i => a i ⬝ᵥ x
      map_add' := by intro x y; funext i; exact dotProduct_add _ _ _
      map_smul' := by intro c x; funext i; exact dotProduct_smul _ _ _ }
  have hsur : Function.Surjective L := by
    intro x
    refine ⟨∑ j, (x j / h j) • b j, ?_⟩
    funext i
    change a i ⬝ᵥ (∑ j, (x j / h j) • b j) = _
    simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul, he, mul_ite, mul_zero,
      sum_ite_eq, mem_univ, ite_true]
    exact div_mul_cancel₀ _ (hp i).ne'
  have hinj : Function.Injective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hc])).mpr hsur
  apply hinj
  rw [map_zero]
  exact funext hz

lemma separates (k : ι) (z : E) (hz : ∀ i, i ≠ k → T.u i ⬝ᵥ z = 0) : z = 0 := by
  let J := (univ : Finset ι).erase k
  have hc : Fintype.card ↥J = n+1 := by simp [J]
  refine dual_separates hc (fun i => T.u i.val) (fun j => T.v k - T.v j.val)
    (fun i => T.height i.val) (fun i => T.height_pos _) ?_ z (fun i => hz _ (ne_of_mem_erase i.property))
  intro i j
  simpa using T.normal_edge k i.val j.val (ne_of_mem_erase i.property)

lemma edges_separate (k : ι) (z : E) (hz : ∀ j, (T.v k - T.v j) ⬝ᵥ z = 0) : z = 0 := by
  let J := (univ : Finset ι).erase k
  have hc : Fintype.card ↥J = n+1 := by simp [J]
  refine dual_separates hc (fun i => T.v k - T.v i.val) (fun j => T.u j.val)
    (fun i => T.height i.val) (fun i => T.height_pos _) ?_ z (fun i => hz _)
  intro i j
  rw [dotProduct_comm, T.normal_edge k j.val i.val (ne_of_mem_erase j.property)]
  by_cases h : i = j
  · subst j; simp
  · simp [h, Ne.symm h]

def total := ∑ i, (T.height i)⁻¹

def weight (i : ι) := (T.height i)⁻¹ / T.total

lemma total_pos : 0 < T.total := sum_pos (fun i _ => inv_pos.mpr (T.height_pos i)) univ_nonempty

lemma weight_pos (i : ι) : 0 < T.weight i := div_pos (inv_pos.mpr (T.height_pos i)) T.total_pos

lemma weight_sum : ∑ i, T.weight i = 1 := by
  simp only [weight, ← sum_div]
  exact div_self T.total_pos.ne'

lemma weight_height (i : ι) : T.weight i * T.height i = 1 / T.total := by
  rw [weight, div_mul_eq_mul_div, inv_mul_cancel₀ (T.height_pos i).ne']

/-- The normals satisfy the required positive dependence; no equilibrium or
rank assumptions are added to the supporting-hyperplane data. -/
lemma equilibrium : ∑ i, T.weight i • T.u i = 0 := by
  have he (j : ι) : T.v j ⬝ᵥ (∑ i, T.weight i • T.u i) =
      (∑ i, T.weight i * T.b i) - 1 / T.total := by
    rw [dotProduct_comm, sum_dotProduct]
    simp only [smul_dotProduct, smul_eq_mul, T.pairing, mul_sub, sum_sub_distrib, mul_ite,
      mul_zero, sum_ite_eq', mem_univ, ite_true, T.weight_height]
  apply T.edges_separate 0
  intro j
  rw [sub_dotProduct, he, he, sub_self]

def weights : FacetWeights n :=
  FacetWeights.ofNormals T.u T.weight T.unit T.equilibrium T.weight_pos T.weight_sum

lemma gram (i j : ι) : T.weights.covariance i j = T.u i ⬝ᵥ T.u j := by
  by_cases h : i = j
  · subst j; simp [FacetWeights.covariance, T.unit]
  · simp [FacetWeights.covariance, h, weights, FacetWeights.ofNormals]

lemma gram_positive (I : Finset ι) (hc : I.card < n+2) : Positive I T.weights.covariance := by
  refine ⟨fun i _ j _ => T.weights.covariance_symm i j, ?_⟩
  intro c h
  obtain ⟨j, hj, hj'⟩ := h
  obtain ⟨k, hk⟩ := not_forall.mp (show ¬∀ k, k ∈ I from fun hall => by
    rw [eq_univ_of_forall hall, card_univ, Fintype.card_fin] at hc
    exact lt_irrefl _ hc)
  let z := ∑ i ∈ I, c i • T.u i
  have hz : z ≠ 0 := by
    intro hzero
    have he : z ⬝ᵥ (T.v k - T.v j) = c j * T.height j := by
      unfold z
      rw [sum_dotProduct, sum_eq_single_of_mem j hj]
      · rw [smul_dotProduct, T.normal_edge k j j (by rintro rfl; contradiction),
          ite_eq_left (rfl : j = j), smul_eq_mul]
      · intro i hi hij
        rw [smul_dotProduct, T.normal_edge k i j (by rintro rfl; contradiction), ite_eq_right hij,
          smul_zero]
    rw [hzero, zero_dotProduct] at he
    exact mul_ne_zero hj' (T.height_pos j).ne' he.symm
  have hpos : 0 < z ⬝ᵥ z := lt_of_le_of_ne
    (sum_nonneg fun _ _ => mul_self_nonneg _) (Ne.symm (mt dotProduct_self_eq_zero.mp hz))
  convert hpos using 1
  unfold z
  simp only [T.gram, sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [dotProduct_comm (T.u j) (T.u i)]
  ring

end FacetSimplex
end PachSelection
