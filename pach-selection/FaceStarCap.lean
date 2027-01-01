module

public import FaceStarConvex

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Star
open Set Disphenoid Disphenoid.Band

variable {D : Box} {P : Model}

/-- The three raw caps on the outside star after decreasing the interior
pair and one outside entry. -/
structure Admissible (P : Model) (x y z : ℝ) : Prop where
  hx : x ≤ 1
  hy : y ≤ 1
  hz : z ≤ 1
  center : P.a*x+P.b*y+P.c*z = 0
  left : P.M*(y+z)-P.w ≤ 0.1575+5.4*min 0.04 (P.M/6.16)
  middle : P.M*(x+z)+P.w ≤ 0.1575+5.4*min 0.04 (P.M/6.16)
  right : P.M*(x+y)+P.M ≤ 0.1575+5.4*min 0.04 (P.M/6.16)

lemma cap_bound (h : Contains D P) {x y r : ℝ} {d : ℚ} (hr : d ≤ r)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (hc : P.M*(x+y)+r ≤ 0.1575+5.4*min 0.04 (P.M/6.16)) : x+y ≤ 1+(D.cap d:ℝ) := by
  unfold Box.cap
  split_ifs with hd
  · have hm : (0:ℝ) < D.m.lo := by exact_mod_cast hd
    push_cast
    rw [← sub_le_iff_le_add']
    apply le_min (by linarith only [hx.2,hy.2])
    apply le_max_of_le_right
    rw [sub_le_sub_iff_right,le_div_iff₀ hm,mul_comm]
    have h₁ := mul_le_mul_of_nonneg_right h.M.1 (add_nonneg hx.1 hy.1)
    have h₂ := min_le_min (le_refl (0.04:ℝ)) (div_le_div_of_nonneg_right h.M.2 (by norm_num : (0:ℝ) ≤ 6.16))
    linarith only [hc,hr,h₁,h₂]
  push_cast
  linarith only [hx.2,hy.2]

lemma box_polygon {X : ℝ → ℝ → ℝ} {F : Band → Band → ℚ} {r : ℚ}
    (h : ClosedChord (fun x y => X x y ≤ (D.top:ℝ))) (h₀ : X 0 0 ≤ (D.top:ℝ))
    (hf : ∀ x y : ℚ, X x y ≤ (F (pt x) (pt y):ℝ))
    (hcorner : Box.corner F r ≤ D.top) {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) 1) (hs : x+y ≤ 1+(r:ℝ)) : X x y ≤ (D.top:ℝ) := by
  simp only [Box.corner,max_le_iff] at hcorner
  have hi (a b : ℚ) (hc : F (pt a) (pt b) ≤ D.top) : X a b ≤ (D.top:ℝ) :=
    (hf a b).trans (by exact_mod_cast hc)
  refine polygon (H := fun a b => X a b ≤ (D.top:ℝ)) h h₀ ?_ ?_ ?_ ?_ hx hy hs
  · simpa only [Rat.cast_one,Rat.cast_zero] using hi 1 0 hcorner.1.1
  · simpa only [Rat.cast_one,Rat.cast_zero] using hi 0 1 hcorner.1.2
  · simpa only [Rat.cast_one] using hi 1 r hcorner.2.1
  simpa only [Rat.cast_one] using hi r 1 hcorner.2.2

lemma Contains.top₁ (h : Contains D P) (hg : Good D) (h₀ : (0:ℝ) ≤ D.top)
    {y z : ℝ} (hy : y ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1)
    (hs : y+z ≤ 1+(D.cap (-D.w.hi):ℝ)) : P.q (balance P.a P.b P.c y z) y z ≤ D.top := by
  refine box_polygon (X := fun y z => P.q (balance P.a P.b P.c y z) y z)
    (F := fun Y Z => D.variance (-(D.b*Y+D.c*Z)/D.a) Y Z) (h.left hg _) ?_ ?_ (le_max_left _ _) hy hz hs
  · simpa [Model.q,balance] using h₀
  intro a b
  have ha := holds_pt a
  have hb := holds_pt b
  exact h.q_bound hg (((h.b.mul ha).add (h.c.mul hb)).neg.div h.a hg.a) ha hb

lemma Contains.top₂ (h : Contains D P) (hg : Good D) (h₀ : (0:ℝ) ≤ D.top)
    {x z : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1)
    (hs : x+z ≤ 1+(D.cap D.w.lo:ℝ)) : P.q x (balance P.b P.a P.c x z) z ≤ D.top := by
  refine box_polygon (X := fun x z => P.q x (balance P.b P.a P.c x z) z)
    (F := fun X Z => D.variance X (-(D.a*X+D.c*Z)/D.b) Z) (h.middle hg _) ?_ ?_
    (le_max_of_le_right (le_max_left _ _)) hx hz hs
  · simpa [Model.q,balance] using h₀
  intro a b
  have ha := holds_pt a
  have hb := holds_pt b
  exact h.q_bound hg ha (((h.a.mul ha).add (h.c.mul hb)).neg.div h.b hg.b) hb

lemma Contains.top₃ (h : Contains D P) (hg : Good D) (h₀ : (0:ℝ) ≤ D.top)
    {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (hs : x+y ≤ 1+(D.cap D.m.lo:ℝ)) : P.q x y (balance P.c P.a P.b x y) ≤ D.top := by
  refine box_polygon (X := fun x y => P.q x y (balance P.c P.a P.b x y))
    (F := fun X Y => D.variance X Y (-(D.a*X+D.b*Y)/D.c)) (h.right hg _) ?_ ?_
    (le_max_of_le_right (le_max_right _ _)) hx hy hs
  · simpa [Model.q,balance] using h₀
  intro a b
  have ha := holds_pt a
  have hb := holds_pt b
  exact h.q_bound hg ha hb (((h.a.mul ha).add (h.b.mul hb)).neg.div h.c hg.c)

end PachSelection.Orthant.Star
