module

public import FaceStarPolygon
public import FaceStarFrame

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Star
open Disphenoid Disphenoid.Band

variable {P : Model} {D : Box} {u v x y t : ℝ}

lemma avg_sq (hu : 0 ≤ u) (hv : 0 ≤ v) (he : u+v = 1) (x y : ℝ) :
    (u*x+v*y)^2 ≤ u*x^2+v*y^2 := by
  linarith only [mul_nonneg (mul_nonneg hu hv) (sq_nonneg (x-y)),
    congrArg (· * (u*x^2+v*y^2)) he]

lemma avg_ratio (hu : 0 ≤ u) (hv : 0 ≤ v) (he : u+v = 1) (x y : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    (u*x+v*y)^2/d ≤ u*(x^2/d)+v*(y^2/d) := by
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (avg_sq hu hv he x y) hd

lemma lower_pos {d : Band} {r : ℝ} (hd : d.Holds r) (h : 0 < d.lo) : 0 < r :=
  lt_of_lt_of_le (by exact_mod_cast h) hd.1

lemma Contains.jensen (h : Contains D P) (hg : Good D) (hu : 0 ≤ u) (hv : 0 ≤ v) (he : u+v = 1)
    (x y z X Y Z : ℝ) : P.q (u*x+v*X) (u*y+v*Y) (u*z+v*Z) ≤ u*P.q x y z+v*P.q X Y Z := by
  have h₁ : (pt 1).Holds 1 := by norm_num [Holds,pt]
  have h₂ : (pt 2).Holds 2 := by norm_num [Holds,pt]
  have ha := (lower_pos (h₂.mul (h₁.sub h.M)) hg.d₁).le
  have hb := (lower_pos (h₂.mul (h₁.add h.M)) hg.d₂).le
  have hc := (lower_pos (h.den hg) hg.d₃).le
  have h₃ := avg_ratio hu hv he (x+y) (X+Y) ha
  have h₄ := avg_ratio hu hv he (x-y) (X-Y) hb
  have h₅ := avg_ratio hu hv he (z+P.w*(x-y)/(1+P.M)) (Z+P.w*(X-Y)/(1+P.M)) hc
  unfold Model.q
  rw [show u*x+v*X+(u*y+v*Y) = u*(x+y)+v*(X+Y) by ring,
    show u*x+v*X-(u*y+v*Y) = u*(x-y)+v*(X-Y) by ring,
    show u*z+v*Z+P.w*(u*(x-y)+v*(X-Y))/(1+P.M) =
      u*(z+P.w*(x-y)/(1+P.M))+v*(Z+P.w*(X-Y)/(1+P.M)) by ring]
  exact (add_le_add (add_le_add h₃ h₄) h₅).trans_eq (by ring)

lemma Contains.level (h : Contains D P) (hg : Good D) (hu : 0 ≤ u) (hv : 0 ≤ v) (he : u+v = 1)
    {x y z X Y Z : ℝ} (h₁ : P.q x y z ≤ t) (h₂ : P.q X Y Z ≤ t) :
    P.q (u*x+v*X) (u*y+v*Y) (u*z+v*Z) ≤ t := by
  refine (h.jensen hg hu hv he x y z X Y Z).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left h₁ hu) (mul_le_mul_of_nonneg_left h₂ hv)).trans_eq ?_
  rw [← add_mul,he,one_mul]

def balance (a b c x y : ℝ) := -(b*x+c*y)/a

lemma balance_mix (a b c x y z t u v : ℝ) : balance a b c (u*x+v*z) (u*y+v*t) =
    u*balance a b c x y+v*balance a b c z t := by unfold balance; ring

lemma Contains.left (h : Contains D P) (hg : Good D) (r : ℝ) :
    ClosedChord (fun y z => P.q (balance P.a P.b P.c y z) y z ≤ r) := by
  intro y z Y Z a b ha hb he h₁ h₂
  rw [balance_mix]; exact h.level hg he h₁ h₂ ha hb

lemma Contains.middle (h : Contains D P) (hg : Good D) (r : ℝ) :
    ClosedChord (fun x z => P.q x (balance P.b P.a P.c x z) z ≤ r) := by
  intro x z X Z a b ha hb he h₁ h₂
  rw [balance_mix]; exact h.level hg he h₁ h₂ ha hb

lemma Contains.right (h : Contains D P) (hg : Good D) (r : ℝ) :
    ClosedChord (fun x y => P.q x y (balance P.c P.a P.b x y) ≤ r) := by
  intro x y X Y a b ha hb he h₁ h₂
  rw [balance_mix]; exact h.level hg he h₁ h₂ ha hb

end PachSelection.Orthant.Star
