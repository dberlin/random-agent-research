module

public import PachTripleTheorem

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open FacetWeights Orthant Real
variable {n : ℕ} (T : FacetSimplex n)
local notation "ι" => Fin (n+2)

lemma triple_excess (hP : Plackett ι) (hn : 3 ≤ n) :
    0 ≤ T.tripleDeficit hn ∧ tripleSlack n * T.weights.U ≤ 4*T.tripleDeficit hn := by
  by_cases hr : T.Regular
  · have he : T.tripleDeficit hn = 0 := by rw [tripleDeficit,T.minimum_regular hn hr,sub_self,mul_zero]
    have hx (i j : ι) (h : i ≠ j) : T.weights.H i j = 0 := by
      have hg := (T.gram i j).trans (T.normals_of_regular hr i j)
      rw [covariance,regular,ite_eq_right h,ite_eq_right h,neg_inj] at hg
      rw [H,ite_eq_right h,hg,sub_self]
    have hy (i : ι) : T.weights.y i = 0 := by
      rw [← T.weights.row i]
      exact Finset.sum_eq_zero fun j hj => by rw [hx i j (Finset.ne_of_mem_erase hj).symm,mul_zero]
    have hu : T.weights.U ≤ 0 := Finset.sup'_le _ _ fun i _ => (hy i).le
    rw [he,le_antisymm hu T.weights.U_nonneg,mul_zero,mul_zero]
    exact ⟨le_rfl,le_rfl⟩
  obtain ⟨h₁,h₂⟩ := T.triple_weight_gap hP hn hr
  exact ⟨h₁.le,by linarith⟩

/-- Linear comparison for an arbitrary above-regular edge, not necessarily
an edge of the maximizing weighted pair. -/
lemma edge_comparison {x r y s L e d : ℝ} (hs : 0 < s) (hL : 0 < L)
    (h : (1+s)*(1-L) = 4*s) (hx : s < x) (hx' : x < 1) (hr : 0 ≤ r) (hr' : r < 1)
    (hd : 0 ≤ d) (hD : 2*s-(1+s)*r ≤ d) (he : 0 ≤ e) (hy : (1-r)*(2*y) = r*(1-x))
    (hg : x+2*y-3*s ≤ e) : L*(x-s) ≤ 2*(e+d) := by
  have h₁ : (1-2*r)*(x-s)+(1+s)*r-2*s ≤ e := by
    linarith only [hy,mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hr'.le),mul_nonneg hr he]
  rcases le_total (1/2) r with h₂|h₂
  · have h₃ : 1 ≤ x+2*y := by
      apply le_of_mul_le_mul_left _ (sub_pos.mpr hr')
      linarith only [hy,mul_nonneg (show 0 ≤ 2*r-1 by linarith) (sub_nonneg.mpr hx'.le)]
    linarith only [hg,h,h₃,he,hd,mul_le_mul_of_nonneg_left (show x-s ≤ 1+s by linarith) hL.le]
  rcases le_total L (1-2*r) with h₃|h₃
  · linarith only [h₁,hD,mul_le_mul_of_nonneg_right h₃ (sub_nonneg.mpr hx.le),hd,he]
  · linarith only [h₁,h,hd,mul_nonneg (show 0 ≤ L-(1-2*r) by linarith)
      (show 0 ≤ 1+s-(x-s) by linarith),mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr hx.le)]

theorem all_edges (hP : Plackett ι) (hn : 3 ≤ n) (i j : ι) :
    tripleSlack n * max 0 (T.weights.H i j) ≤
      2*(T.tripleDeficit hn + (T.weights.d i+T.weights.d j)) := by
  let F := T.weights
  have he := (T.triple_excess hP hn).1
  have hd := add_nonneg (F.d_nonneg i) (F.d_nonneg j)
  rcases le_or_gt (F.H i j) 0 with h|h
  · rw [max_eq_left h,mul_zero]
    exact mul_nonneg (by norm_num) (add_nonneg he hd)
  have hij : i ≠ j := by intro h'; subst j; simp [H] at h
  rw [max_eq_right h.le,H,ite_eq_right hij]
  rw [H,ite_eq_right hij] at h
  let r := F.w i+F.w j
  let y := r*(1-F.x i j)/(1-r)/2
  have hr : r < 1 := (F.third_weighted (by omega) hij).1
  have hr₀ : 0 ≤ r := add_nonneg (F.pos i).le (F.pos j).le
  have hx := (T.normal_range (by omega) hij).2
  have hs : 0 < s n := by unfold s; positivity
  have hy : (1-r)*(2*y) = r*(1-F.x i j) := by
    have hr' := sub_pos.mpr hr
    unfold y
    field_simp
  have hy₀ : 0 ≤ y := by
    unfold y
    exact div_nonneg (div_nonneg (mul_nonneg hr₀ (sub_nonneg.mpr hx.le)) (sub_nonneg.mpr hr.le))
      (by norm_num)
  have ht := FacetWeights.triple_identity (n := n)
  have hl : (1+s n)*(1-tripleSlack n) = 4*s n := by
    unfold tripleSlack
    rw [sub_sub_cancel,show 4 / ((n:ℝ)+2) = 2 * (2 / ((n:ℝ)+2)) by ring,
      mul_left_comm,ht]
    ring
  refine edge_comparison hs (tripleSlack_pos hn) hl
    (sub_pos.mp h) hx hr₀ hr hd ?_ he hy ?_
  · have h₁ : -F.y i ≤ F.d i := le_max_right _ _
    have h₂ : -F.y j ≤ F.d j := le_max_right _ _
    unfold FacetWeights.y at h₁ h₂
    unfold r
    rw [show 2 / ((n:ℝ)+2) = 2 * (1 / ((n:ℝ)+2)) by ring] at ht
    linarith only [h₁,h₂,ht]
  · rcases le_total (3*s n) (F.x i j+2*y) with hg|hg
    · exact T.triple_pair_deficit hP hn hij hy₀ (by linarith) hy hg
    · exact (sub_nonpos.mpr hg).trans he

end PachSelection.FacetSimplex
