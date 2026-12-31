module

public import PachTripleGap
public import PachTripleArc
public import PachTripleDeficit
public import PachAngleTheorem

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open Real Orthant FacetWeights
variable {n : ℕ} (T : FacetSimplex n)
local notation "ι" => Fin (n+2)

lemma triple_pair_deficit (hP : Plackett ι) (hn : 3 ≤ n) {i j : ι} (hij : i ≠ j)
    {y : ℝ} (hy : 0 ≤ y) (hxy : 0 ≤ T.weights.x i j+y)
    (he : (1-(T.weights.w i+T.weights.w j))*(2*y) = (T.weights.w i+T.weights.w j)*(1-T.weights.x i j))
    (hg : 3*s n ≤ T.weights.x i j+2*y) :
    T.weights.x i j+2*y-3*s n ≤ T.tripleDeficit hn := by
  obtain ⟨hr,k,hki,hkj,hk⟩ := T.weights.third_weighted (by omega) hij
  rw [← he,mul_div_cancel_left₀ _ (sub_pos.mpr hr).ne'] at hk
  exact (arc_triple_gap (T.normal_range (by omega) hij).2 (T.normal_range (by omega) hki.symm).2
    (T.normal_range (by omega) hkj.symm).2 hy hxy hk (by unfold s; positivity) hg).trans
    (T.triple_deficit_ge hP hn hij hki hkj)

/-- Strict triple deficit and its quantitative control of the maximum
weight excess, using the same selected triple for both conclusions. -/
theorem triple_weight_gap (hP : Plackett ι) (hn : 3 ≤ n) (h : ¬T.Regular) :
    0 < T.tripleDeficit hn ∧ tripleSlack n*T.weights.U/4 ≤ T.tripleDeficit hn := by
  let F := T.weights
  have hm : F.M ≤ 1 := (T.max_lt_one (by omega)).le
  obtain ⟨i,j,hij,hp,hP'⟩ := F.triple_pair hn hm (T.nonflat h)
  let r := F.w i+F.w j
  let y := r*(1-F.x i j)/(1-r)/2
  have hr : r < 1 := (F.third_weighted (by omega) hij).1
  have hr₀ : 0 ≤ r := add_nonneg (F.pos i).le (F.pos j).le
  have he : (1-r)*(2*y) = r*(1-F.x i j) := by
    have hd := sub_pos.mpr hr
    unfold y
    field_simp
  have ht := FacetWeights.triple_identity (n := n)
  have hl : (1+s n)*(1-tripleSlack n) = 4*s n := by
    unfold tripleSlack
    rw [sub_sub_cancel,show 4 / ((n:ℝ)+2) = 2 * (2 / ((n:ℝ)+2)) by ring,
      mul_left_comm,ht]
    ring
  have hu : (1+s n)*r-2*s n ≤ 2*F.U := by
    have hi := F.y_le i
    have hj := F.y_le j
    unfold FacetWeights.y at hi hj
    unfold r
    have oneUnit := ht
    rw [show 2 / ((n:ℝ)+2) = 2 * (1 / ((n:ℝ)+2)) by ring] at oneUnit
    linarith only [oneUnit,hi,hj]
  obtain ⟨hx,hx'⟩ := T.normal_range (by omega) hij
  have hs : 0 < s n := by unfold s; positivity
  obtain ⟨hy,hxy,hg,hgap⟩ := triple_scalar hs (tripleSlack_pos hn) hl F.U_nonneg
    (F.triple_weight_range hm) hr₀ hr hx.le hx'.le he hu
    (by unfold r; linarith only [hp,ht]) (by unfold r; linarith only [hP',ht])
  have hbound := T.triple_pair_deficit hP hn hij hy hxy he hg.le
  exact ⟨(sub_pos.mpr hg).trans_le hbound,hgap.trans hbound⟩

theorem minimum_three_strict (hP : Plackett ι) (hn : 3 ≤ n) (h : ¬T.Regular) :
    T.minimumAngle hn < benchmark hn := by
  have hg := (T.triple_weight_gap hP hn h).1
  unfold tripleDeficit at hg
  exact sub_pos.mp (pos_of_mul_pos_right hg (by positivity))

/-- Theorem 11, global codimension-three comparison for `N ≥ 5` facets,
including attainment and rigidity in the domain of actual Gaussian angles. -/
theorem three_maximin (hP : Plackett ι) (hn : 3 ≤ n) :
    IsGreatest {r : ℝ | ∃ U : FacetSimplex n, IsLeast (U.faceAngles 3) r} (benchmark hn) ∧
    ∀ U : FacetSimplex n, IsLeast (U.faceAngles 3) (benchmark hn) ↔ U.Regular := by
  have he (U : FacetSimplex n) (hr : U.Regular) : IsLeast (U.faceAngles 3) (benchmark hn) := by
    rw [← U.minimum_regular hn hr]
    exact U.minimum_isLeast hn
  obtain ⟨U,hu⟩ := regular_exists n
  refine ⟨⟨⟨U,he U hu⟩,?_⟩, fun V => ⟨fun hv => ?_,he V⟩⟩
  · rintro _ ⟨V,hv⟩
    rw [← (V.minimum_isLeast hn).unique hv]
    by_cases hr : V.Regular
    · exact (V.minimum_regular hn hr).le
    · exact (V.minimum_three_strict hP hn hr).le
  · by_contra hr
    exact (V.minimum_three_strict hP hn hr).ne ((V.minimum_isLeast hn).unique hv)

end PachSelection.FacetSimplex
