module

public import PachTriple
public import PachFacetExtension
public import PachFacetSimplex

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open Finset Real Orthant FacetWeights
variable {n : ℕ} (T : FacetSimplex n)
local notation "ι" => Fin (n+2)

/-- Any point strictly inside the three inward halfspaces is cut off by an
outside halfspace. Applied to the centroid in the normal three-span. -/
lemma separating_facet (I : Finset ι) (hI : I.Nonempty) (z : Fin (n+1) → ℝ)
    (hz : ∀ i ∈ I, T.u i ⬝ᵥ z < 0) : ∃ j ∉ I, 0 < T.u j ⬝ᵥ z := by
  have h := congrArg (fun v => v ⬝ᵥ z) T.equilibrium
  simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct] at h
  by_contra! he
  obtain ⟨i, hi⟩ := hI
  have hneg : ∑ j, T.weight j * (T.u j ⬝ᵥ z) < 0 := by
    refine sum_neg' (fun j _ => mul_nonpos_of_nonneg_of_nonpos (T.weight_pos j).le ?_)
      ⟨i, mem_univ i, mul_neg_of_pos_of_neg (T.weight_pos i) (hz i hi)⟩
    by_cases hj : j ∈ I
    · exact (hz j hj).le
    · exact he j hj
  exact hneg.ne h

/-- A pair of unit normals in a proper principal block has strictly
subunit absolute correlation, without endpoint conventions. -/
lemma max_lt_one (hn : 1 ≤ n) : T.weights.M < 1 := by
  obtain ⟨i,j,hij,he⟩ := edge_attained T.weights.x
  have hc : ({i,j} : Finset ι).card = 2 := by simp [hij]
  have hd := positive_pair_det (T.gram_positive {i,j} (by omega)) (i := i) (j := j)
    (by simp) (by simp) hij
  simp only [pairDet, covariance, ite_true, ite_eq_right hij, neg_sq, he] at hd
  unfold M
  nlinarith

/-- Exact large-pair reduction to the three chosen incident halfspaces. -/
theorem large_triangle (hP : Plackett ι) (hn : 2 ≤ n) :
    ∃ I : Finset ι, I.card = 3 ∧ T.weights.angle I ≤ 1/8 - arcsin T.weights.M / (4*π) := by
  let F := T.weights
  obtain ⟨i,j,k,hij,hki,hkj,he,habs⟩ := F.selected_triangle (by omega) (T.max_lt_one (by omega)).le
  let I : Finset ι := {i,j,k}
  have hc : I.card = 3 := by simp [I,hij,hki.symm,hkj.symm]
  have hp : Positive I F.covariance := T.gram_positive _ (by omega)
  have h := triple hP hp hc (by simp [covariance])
  have hf (p q : ι) (hpq : p ≠ q) : arcsin (F.covariance p q - Orthant.diag F.covariance p q) =
      -arcsin (F.x p q) := by simp [covariance, Orthant.diag, hpq]
  have hd (p : ι) : arcsin (F.covariance p p - Orthant.diag F.covariance p p) = 0 := by simp [Orthant.diag]
  rw [ratio, hc] at h
  have hsum : (∑ p ∈ I, ∑ q ∈ I, arcsin (F.covariance p q - Orthant.diag F.covariance p q)) =
      -2 * (arcsin F.M + arcsin (F.x i k) + arcsin (F.x j k)) := by
    unfold I
    simp only [sum_insert (show i ∉ ({j,k} : Finset ι) by simp [hij,hki.symm]),
      sum_insert (show j ∉ ({k} : Finset ι) by simp [hkj.symm]), sum_singleton,
      hf i j hij, hf j i hij.symm, hf i k hki.symm, hf k i hki, hf j k hkj.symm, hf k j hkj,
      hd, F.symm j i, F.symm k i, F.symm k j, he]
    ring
  rw [hsum] at h
  have hmono := arcsin_le_arcsin ((neg_le_abs _).trans habs)
  rw [arcsin_neg] at hmono
  refine ⟨I,hc,?_⟩
  change probability I F.covariance ≤ 1/8 - arcsin F.M / (4*π)
  rw [le_sub_comm, div_le_iff₀ (by positivity)]
  linarith only [h, hmono]

end PachSelection.FacetSimplex
