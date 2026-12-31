module

public import ArcFacets

@[expose] public section
noncomputable section
namespace PachSelection.Spherical.Arc
open Real MeasureTheory Finset Orthant

lemma positive_pair {ι κ : Type} [DecidableEq ι] [Fintype κ] (u : ι → κ → ℝ)
    (hu : ∀ i, u i ⬝ᵥ u i = 1) {i j : ι} (ne : i ≠ j) :
    2*π*chance {i,j} u = arccos (-(u i ⬝ᵥ u j)) := by
  have eq : chance {i,j} u = drop (u i) (-u j) := by
    change (∫ x, mask {i,j} u x ∂iid κ) = ∫ x, cut (u i) (-u j) x ∂iid κ
    apply integral_congr_ae
    filter_upwards with x
    simp only [mask,prod_insert (show i ∉ ({j} : Finset ι) by simp [ne]),prod_singleton,
      cut_eq,neg_dotProduct,neg_lt_zero]
  rw [eq,transition (hu i) (by rw [neg_dotProduct,dotProduct_neg,neg_neg,hu]),dotProduct_neg]

end PachSelection.Spherical.Arc

namespace PachSelection.FacetSimplex
open Real Orthant FacetWeights
variable {n : ℕ} (T : FacetSimplex n)

lemma pair_angle_arccos (hn : 1 ≤ n) {i j : Fin (n+2)} (ne : i ≠ j) :
    2*π*T.internalAngle {i,j} = arccos (T.weights.x i j) := by
  have hc : ({i,j} : Finset (Fin (n+2))).card = 2 := by simp [ne]
  have eq : Spherical.gram T.u = T.weights.covariance := funext fun a => funext fun b => (T.gram a b).symm
  have f := Spherical.Arc.positive_pair T.u T.unit ne
  rw [Spherical.chance_eq _ (T.gram_positive _ (by omega)) eq,← T.gram i j] at f
  rw [T.internalAngle_eq,angle]
  simpa only [covariance,ite_eq_right ne,neg_neg] using f

lemma dihedral_gap (hn : 2 ≤ n) :
    T.weights.M - s n ≤ 2*π*(benchmark hn - T.minimumAngle hn) := by
  obtain ⟨i,j,hij,h⟩ := edge_attained T.weights.x
  have hc : ({i,j} : Finset (Fin (n+2))).card = 2 := by simp [hij]
  obtain ⟨U,hU⟩ := regular_exists n
  have eq : U.weights.x i j = s n := by
    have e := (U.gram i j).trans (U.normals_of_regular hU i j)
    simpa only [regular,covariance,ite_eq_right hij,neg_inj] using e
  have f := U.pair_angle_arccos (by omega) hij
  rw [eq,U.regular_attains hU,← benchmark_eq hn hc] at f
  have g := T.pair_angle_arccos (by omega) hij
  have gt : T.weights.x i j = T.weights.M := h
  rw [gt] at g
  have upper := (T.max_lt_one (by omega)).le
  have lower : -1 ≤ s n := le_trans (by norm_num : (-1:ℝ) ≤ 0) (by unfold s; positivity)
  have d := abs_sin_sub_sin_le (arcsin T.weights.M) (arcsin (s n))
  rw [sin_arcsin (lower.trans T.weights.s_le) upper,sin_arcsin lower (T.weights.s_le.trans upper),
    abs_of_nonneg (sub_nonneg.mpr T.weights.s_le),
    abs_of_nonneg (sub_nonneg.mpr (arcsin_le_arcsin T.weights.s_le))] at d
  rw [arccos] at f g
  linarith only [f,g,d,mul_le_mul_of_nonneg_left (T.minimum_le hn hc) pi_pos.le]

end PachSelection.FacetSimplex
