module

public import FaceStarSigns
public import FaceStarThreshold

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Star
open Set Real

/-- A checked box records rational bounds for `q`, `M²q` and the square
root in the error term, as well as a sufficient strict scalar gap. -/
structure Score (D : Box) (k : ℝ) : Prop extends Good D where
  lo : (0:ℝ) ≤ D.m.lo
  hi : (D.m.hi:ℝ) ≤ 0.374
  nonneg : (0:ℝ) ≤ D.top
  max_score : (D.m.hi:ℝ)^2*D.top < 0.465
  k_nonneg : 0 ≤ k
  root : (D.top:ℝ) ≤ k^2*(1-(D.m.hi:ℝ)^2*D.top)
  gap : let g := 1+(D.m.lo:ℝ)^2/6+3*(D.m.lo:ℝ)^4/40-0.017*(3.1416-2*D.m.lo)*(D.m.hi:ℝ)^2*k^3
        capA D.m.lo < g ∨ (0:ℝ) < D.m.lo ∧ capB D.m.lo < g

variable {D : Box} {P : Model} {q k : ℝ}

lemma score_of_test (ht : D.test = true) : ∃ k : ℝ, Score D k := by
  simp only [Box.test,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨hg,hl,hh,hq,hs,hk,hr,hm⟩ := ht
  let t := Disphenoid.Band.lowerRoot (D.top/(1-D.score D.top))+0.000001
  refine ⟨(t:ℝ),good_of_regular hg,by exact_mod_cast hl,?_,by exact_mod_cast hq,?_,?_,?_,?_⟩
  · have hi := (Rat.cast_le (K := ℝ)).mpr hh; push_cast at hi; exact hi
  · unfold Box.score at hs
    have hi := (Rat.cast_lt (K := ℝ)).mpr hs; push_cast at hi; exact hi
  · exact_mod_cast (show (0:ℚ) ≤ t from hk)
  · change D.top ≤ t^2*(1-D.score D.top) at hr
    unfold Box.score at hr
    have hi := (Rat.cast_le (K := ℝ)).mpr hr; push_cast at hi; exact hi
  change _ < D.gap t ∨ 0 < D.m.lo ∧ _ < D.gap t at hm
  unfold Box.gap at hm
  rcases hm with h|⟨h,h'⟩
  · left
    have hi := (Rat.cast_lt (K := ℝ)).mpr h; push_cast at hi; exact hi
  refine Or.inr ⟨by exact_mod_cast h,?_⟩
  have hi := (Rat.cast_lt (K := ℝ)).mpr h'; push_cast at hi; exact hi

lemma Score.variance (g : Score D k) (h : Contains D P) (hq : q ≤ D.top) :
    P.M^2*q ≤ (D.m.hi:ℝ)^2*D.top :=
  (mul_le_mul_of_nonneg_left hq (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (g.lo.trans h.M.1) h.M.2 2) g.nonneg)

lemma Score.sqrt_bound (g : Score D k) (h : Contains D P) (hq : q ≤ D.top) :
    √(q/(1-P.M^2*q)) ≤ k := by
  have he := g.variance h hq
  apply Real.sqrt_le_iff.mpr
  refine ⟨g.k_nonneg,(div_le_iff₀ (by linarith only [he,g.max_score] : 0 < 1-P.M^2*q)).mpr ?_⟩
  exact (hq.trans g.root).trans (mul_le_mul_of_nonneg_left (sub_le_sub_left he _) (sq_nonneg _))

lemma Score.compare (g : Score D k) (h : Contains D P) (hq : q ≤ D.top) :
    let r := √(q/(1-P.M^2*q))
    capA P.M < lossBound P.M r ∨ capB P.M < lossBound P.M r := by
  let r := √(q/(1-P.M^2*q))
  have hp := g.lo.trans h.M.1
  have hu := h.M.2.trans g.hi
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have h₁ : P.M ≤ arcsin P.M := by
    linarith only [arc_lower hp (by linarith only [hu]),show 0 ≤ P.M^3 by positivity,show 0 ≤ P.M^5 by positivity]
  have h₂ : π-2*arcsin P.M ≤ 3.1416-2*(D.m.lo:ℝ) := by linarith only [h₁,h.M.1,Real.pi_lt_d4]
  have h₃ : 0 ≤ 3.1416-2*(D.m.lo:ℝ) := by linarith only [h.M.1,hu]
  have h₄ := mul_le_mul (mul_le_mul h₂ (pow_le_pow_left₀ hp h.M.2 2) (sq_nonneg _) h₃)
    (pow_le_pow_left₀ hr (g.sqrt_bound h hq) 3) (pow_nonneg hr 3) (mul_nonneg h₃ (sq_nonneg _))
  have hi : 1+(D.m.lo:ℝ)^2/6+3*(D.m.lo:ℝ)^4/40-0.017*(3.1416-2*D.m.lo)*(D.m.hi:ℝ)^2*k^3 ≤
      lossBound P.M r := by
    unfold lossBound
    linarith only [pow_le_pow_left₀ g.lo h.M.1 2,pow_le_pow_left₀ g.lo h.M.1 4,h₄]
  rcases g.gap with ha|⟨hb,hh⟩
  · left
    apply lt_of_le_of_lt _ (ha.trans_le hi)
    unfold capA
    exact sub_le_sub_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (min_le_min h.M.1 (le_refl (0.2464:ℝ))) (by norm_num)) (by norm_num)) _
  exact Or.inr (lt_of_le_of_lt (div_le_div_of_nonneg_left (by norm_num) hb h.M.1) (hh.trans_le hi))

end PachSelection.Orthant.Star
