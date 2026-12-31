module

public import ArcWeights

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open Real Orthant FacetWeights
variable {n : ℕ} (T : FacetSimplex n)

/-- Frobenius stability for actual face angles; no multivariate
    orthant differentiation theorem is used. -/
theorem global_stability (hn : 3 ≤ n) :
    tripleSlack n ^ 2 / (744*π*((n:ℝ)+2)^2) * T.weights.distance ≤
      benchmark hn - T.minimumAngle hn := by
  by_cases reg : T.Regular
  · rw [T.regular_distance_zero reg,T.minimum_regular hn reg,sub_self,mul_zero]
  have hh (i j : Fin (n+2)) : |T.weights.H i j| ≤ 2 := by
    by_cases hij : i = j
    · rw [H,ite_eq_left hij,abs_zero]; norm_num
    have hs : s n ≤ 1 := by unfold s; rw [div_le_one (by positivity)]; simp
    obtain ⟨h₁,h₂⟩ := T.normal_range (by omega) hij
    rw [H,ite_eq_right hij,abs_le]
    constructor <;> linarith [show 0 ≤ s n by unfold s; positivity]
  obtain ⟨he,hu⟩ := T.weight_loss hn reg
  have hm := T.weights.defectMass_bound hn he.le hu (T.edge_loss hn he.le)
  have hL : tripleSlack n ≤ 1 := by unfold tripleSlack; exact sub_le_self _ (by positivity)
  have hU : tripleSlack n^2*T.weights.U ≤ 4*T.tripleDeficit hn := by
    linarith only [hu,mul_le_mul_of_nonneg_right hL
      (mul_nonneg (tripleSlack_pos hn).le T.weights.U_nonneg)]
  have h : tripleSlack n^2*T.weights.distance ≤ 186*((n:ℝ)+2)^2*T.tripleDeficit hn := by
    linarith only [mul_le_mul_of_nonneg_left (T.weights.distance_from_mass hh) (sq_nonneg (tripleSlack n)),
      mul_le_mul_of_nonneg_left hm (show 0 ≤ (n:ℝ)+2 by positivity),
      mul_le_mul_of_nonneg_left hU (sq_nonneg ((n:ℝ)+2)),mul_nonneg (sq_nonneg ((n:ℝ)+2)) he.le]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  unfold tripleDeficit at h
  linarith only [h]

/-- If every triple is within ε of the extremal angle from below, the
    full Gram discrepancy is controlled without identifying a worst face. -/
theorem near_regular (hn : 3 ≤ n) {ε : ℝ}
    (good : ∀ I : Finset (Fin (n+2)), I.card = 3 → regularAngle I - ε ≤ T.directionAngle I) :
    T.weights.distance ≤ 744*π*((n:ℝ)+2)^2 * ε / tripleSlack n^2 := by
  obtain ⟨I,hc,h⟩ := T.minimum_attained hn
  have g := good I hc
  rw [T.directionAngle_eq _ (by omega),h,← benchmark_eq hn hc] at g
  have b := (T.global_stability hn).trans (show benchmark hn-T.minimumAngle hn ≤ ε by linarith only [g])
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at b
  rw [le_div_iff₀ (pow_pos (tripleSlack_pos hn) 2)]
  linarith only [b]

end PachSelection.FacetSimplex
