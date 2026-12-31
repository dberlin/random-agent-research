module

public import ArcLoss
public import PachTripleStability

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open Real Orthant FacetWeights
variable {n : ℕ} (T : FacetSimplex n)

private lemma split_weight (hn : 3 ≤ n) {i j : Fin (n+2)} (ne : i ≠ j) :
    0 ≤ T.weights.w i+T.weights.w j ∧ T.weights.w i+T.weights.w j < 1 ∧
      ∃ y : ℝ, 0 ≤ y ∧ (1-(T.weights.w i+T.weights.w j))*(2*y) =
        (T.weights.w i+T.weights.w j)*(1-T.weights.x i j) := by
  let r := T.weights.w i+T.weights.w j
  have low : 0 ≤ r := add_nonneg (T.weights.pos i).le (T.weights.pos j).le
  have high : r < 1 := (T.weights.third_weighted (by omega) ne).1
  have hd := sub_pos.mpr high
  have hx := sub_pos.mpr (T.normal_range (by omega) ne).2
  refine ⟨low,high,r*(1-T.weights.x i j)/(1-r)/2,by positivity,?_⟩
  change (1-r)*(2*(r*(1-T.weights.x i j)/(1-r)/2)) = r*(1-T.weights.x i j)
  field_simp

private lemma slack_identities (k : ℕ) :
    (1+s k)*(1-tripleSlack k) = 4*s k ∧ (1+s k)*(1/((k:ℝ)+2)) = s k := by
  have ht := FacetWeights.triple_identity (n := k)
  constructor
  · unfold tripleSlack
    rw [sub_sub_cancel,show 4 / ((k:ℝ)+2) = 2 * (2 / ((k:ℝ)+2)) by ring,
      mul_left_comm,ht]
    ring
  · rw [show 2 / ((k:ℝ)+2) = 2 * (1 / ((k:ℝ)+2)) by ring] at ht
    linarith only [ht]

lemma weight_loss (hn : 3 ≤ n) (irr : ¬ T.Regular) :
    0 < T.tripleDeficit hn ∧ tripleSlack n*T.weights.U ≤ 4*T.tripleDeficit hn := by
  let F := T.weights
  have hm : F.M ≤ 1 := (T.max_lt_one (by omega)).le
  obtain ⟨i,j,ne,h₁,h₂⟩ := F.triple_pair hn hm (T.nonflat irr)
  obtain ⟨lo,hi,y,_,he⟩ := T.split_weight hn ne
  have hs : 0 < s n := by unfold s; positivity
  have h := FacetWeights.triple_identity (n:=n)
  have row (a) := F.y_le a
  unfold FacetWeights.y at row
  obtain ⟨left,right⟩ := T.normal_range (by omega) ne
  obtain ⟨hy,hxy,hg,hu⟩ := triple_scalar hs (tripleSlack_pos hn)
    (slack_identities n).1 F.U_nonneg (F.triple_weight_range hm) lo hi
    left.le right.le he (by linarith only [(slack_identities n).2,row i,row j]) (by linarith only [h,h₁]) (by linarith only [h,h₂])
  have e := T.priced_pair hn ne hy hxy he hg.le
  exact ⟨(sub_pos.mpr hg).trans_le e,by linarith only [hu,e]⟩

lemma edge_loss (hn : 3 ≤ n) (he : 0 ≤ T.tripleDeficit hn) (i j : Fin (n+2)) :
    tripleSlack n*max 0 (T.weights.H i j) ≤ 2*(T.tripleDeficit hn + (T.weights.d i+T.weights.d j)) := by
  have hd := add_nonneg (T.weights.d_nonneg i) (T.weights.d_nonneg j)
  rcases le_or_gt (T.weights.H i j) 0 with h|h
  · rw [max_eq_left h,mul_zero]
    exact mul_nonneg (by norm_num) (add_nonneg he hd)
  have ne : i ≠ j := by intro t; subst j; simp [H] at h
  rw [max_eq_right h.le,H,ite_eq_right ne]
  rw [H,ite_eq_right ne] at h
  obtain ⟨lo,hi,y,hy,eq⟩ := T.split_weight hn ne
  have hs : 0 < s n := by unfold s; positivity
  refine edge_comparison hs (tripleSlack_pos hn) (slack_identities n).1
    (sub_pos.mp h) (T.normal_range (by omega) ne).2 lo hi hd ?_ he eq ?_
  · have d (a) : -T.weights.y a ≤ T.weights.d a := le_max_right _ _
    unfold FacetWeights.y at d
    linarith only [(slack_identities n).2,d i,d j]
  rcases le_total (3*s n) (T.weights.x i j+2*y) with hb|hb
  · exact T.priced_pair hn ne hy (by linarith only [hs,h,hy]) eq hb
  exact (sub_nonpos.mpr hb).trans he

end PachSelection.FacetSimplex
