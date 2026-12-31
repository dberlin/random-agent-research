module

public import ArcPairMass
public import ArcStability

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open Real Orthant FacetWeights
variable {n : ℕ} (T : FacetSimplex n)

theorem pair_stability (hn : 2 ≤ n) :
    1/(32*π*((n:ℝ)+2)^2) * T.weights.distance ≤ benchmark hn - T.minimumAngle hn := by
  have hh (i j : Fin (n+2)) : |T.weights.H i j| ≤ 2 := by
    by_cases hij : i = j
    · rw [H,ite_eq_left hij,abs_zero]; norm_num
    have hs : s n ≤ 1 := T.weights.s_le.trans (T.max_lt_one (by omega)).le
    have h₀ : 0 ≤ s n := by unfold s; positivity
    obtain ⟨lo,hi⟩ := T.normal_range (by omega) hij
    rw [H,ite_eq_right hij,abs_le]
    constructor <;> linarith only [hs,h₀,lo,hi]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [T.weights.distance_ceiling hh,
    mul_le_mul_of_nonneg_left (T.dihedral_gap hn) (sq_nonneg ((n:ℝ)+2))]

/-- For both small codimensions in Theorem 11 the linear estimate holds
    on the entire space, hence in any Frobenius neighborhood. -/
theorem low_codimension {q : ℕ} (hq : 2 ≤ q) (small : q ≤ 3) (hn : q ≤ n) :
    ∃ c : ℝ, 0 < c ∧ ∀ U : FacetSimplex n,
      c * U.weights.distance ≤ benchmark hn - U.minimumAngle hn := by
  rcases show q = 2 ∨ q = 3 by omega with rfl|rfl
  · exact ⟨1/(32*π*((n:ℝ)+2)^2),by positivity,fun U => U.pair_stability hn⟩
  · have := tripleSlack_pos hn
    exact ⟨tripleSlack n^2/(744*π*((n:ℝ)+2)^2),by positivity,fun U => U.global_stability hn⟩

theorem small_maximin {q : ℕ} (hq : 2 ≤ q) (small : q ≤ 3) (hn : q ≤ n) :
    IsGreatest {r : ℝ | ∃ U : FacetSimplex n, IsLeast (U.faceAngles q) r} (benchmark hn) ∧
    ∀ U : FacetSimplex n, IsLeast (U.faceAngles q) (benchmark hn) ↔ U.Regular := by
  obtain ⟨c,hc,h⟩ := low_codimension hq small hn
  have reg (U : FacetSimplex n) (hu : U.Regular) : IsLeast (U.faceAngles q) (benchmark hn) := by
    rw [← U.minimum_regular hn hu]
    exact U.minimum_isLeast hn
  obtain ⟨U,hu⟩ := regular_exists n
  refine ⟨⟨⟨U,reg U hu⟩,?_⟩,fun V => ⟨?_,reg V⟩⟩
  · rintro _ ⟨V,hv⟩
    rw [← (V.minimum_isLeast hn).unique hv]
    exact sub_nonneg.mp ((mul_nonneg hc.le V.weights.distance_nonneg).trans (h V))
  · intro hv
    by_contra irr
    exact (sub_pos.mp ((mul_pos hc (V.weights.distance_pos (V.nonflat irr))).trans_le (h V))).ne
      ((V.minimum_isLeast hn).unique hv)

end PachSelection.FacetSimplex
