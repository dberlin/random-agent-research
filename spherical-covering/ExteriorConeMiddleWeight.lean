module

public import ExteriorConeMiddle
public import ExteriorConeGuideModel

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone
open Real MeasureTheory

variable {s : Strip} {n : ℕ} {K x : ℝ}

/-- The mass alone works everywhere, in particular on the closed right half. -/
theorem mass_le_middleWeight (s : Strip) (n : ℕ) (K x : ℝ) :
    angularM n x ≤ middleWeight s n K x := by
  have ha : 0 ≤ s.b.ap := by cases s <;> norm_num [Strip.b]
  exact le_add_of_nonneg_right (mul_nonneg ha (le_max_left _ _))

def middleWeightLeft (s : Strip) (n : ℕ) (K x : ℝ) :=
  let d := √K*((K-1)/(1-1/(n:ℝ))-K*x*angularN n x)
  angularM n x + s.b.ap*(L s n K*angularG₀ n x - 1.01*angularM n x + s.b.beta*d)

private lemma retained_nonneg (n : ℕ) (x : ℝ) : 0 ≤ angularN n x := by
  apply integral_nonneg
  intro y
  change 0 ≤ angularZ n x y * angularKernel n x y
  unfold angularZ angularKernel
  rcases le_total 0 (1 + (2*x*y + y^2) / (n:ℝ)) with h|h
  · exact mul_nonneg (inv_nonneg.mpr (sqrt_nonneg _)) (Real.rpow_nonneg h _)
  rw [Real.sqrt_eq_zero_of_nonpos h,inv_zero,zero_mul]

/-- At and to the left of zero the lower beta endpoint minimizes the
linear term. Dropping the maximum then gives a signed lower bound. -/
theorem middleWeightLeft_le (hs : s.Covers n K) (hx : x ≤ 0) :
    middleWeightLeft s n K x ≤ middleWeight s n K x := by
  have ha : 0 ≤ s.b.ap := by cases s <;> norm_num [Strip.b]
  have hb : s.b.beta ≤ (rightRow s).betaMax := by cases s <;> norm_num [Strip.b,rightRow]
  have hn : 0 < 1-1/(n:ℝ) := sub_pos.mpr ((div_lt_one (by linarith [hs.1] : 0 < (n:ℝ))).mpr
    (by linarith [hs.1]))
  have hd : 0 ≤ √K*((K-1)/(1-1/(n:ℝ))-K*x*angularN n x) :=
    mul_nonneg (sqrt_nonneg _) (sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (zero_lt_one.trans hs.2.1).le hx) (retained_nonneg n x)).trans
        (div_nonneg (sub_nonneg.mpr hs.2.1.le) hn.le)))
  unfold middleWeightLeft middleWeight
  dsimp only
  rw [min_eq_left (mul_le_mul_of_nonneg_right hb hd)]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (le_max_right _ _) ha) _

/-- Use the mass at zero; `middleWeightLeft_le` also covers a closed box
ending there, without requiring a strict sign test. -/
def simpleWeight (s : Strip) (n : ℕ) (K x : ℝ) :=
  if 0 ≤ x then angularM n x else middleWeightLeft s n K x

theorem simpleWeight_le (hs : s.Covers n K) (x : ℝ) :
    simpleWeight s n K x ≤ middleWeight s n K x := by
  unfold simpleWeight
  split
  · exact mass_le_middleWeight s n K x
  · exact middleWeightLeft_le hs (le_of_not_ge ‹¬ 0 ≤ x›)

/-- Transfer either choice of lower weight to the exact middle test. The
sign of A is what makes both quadratic tests monotone in W. -/
theorem middle_of_weight (hs : s.Covers n K) (t T : ℝ) {W : ℝ}
    (hw : W ≤ middleWeight s n K x) :
    let a := axis n K T
    let D := Divide.first n a x
    let D₂ := Divide.second n a x
    let A := Divide.basePrice hs t T (diffAt a (diffAt a (angularG₀ n)) x) D₂ -
      √K * Divide.linearPrice hs t T D
    let J := Divide.baseAux hs t T D + s.b.theta * √K * Divide.column hs t T (Diagonal.moment n x)
    let RN := √K*angularN n x
    0 ≤ A → 0 ≤ W → RN^2 ≤ s.b.av*A*W → J^2 ≤ s.b.aj*A*W → MiddleCheck hs t T x := by
  intro a D D₂ A J RN hA hW hv hj
  have hav : 0 ≤ s.b.av := by cases s <;> norm_num [Strip.b]
  have haj : 0 ≤ s.b.aj := by cases s <;> norm_num [Strip.b]
  exact ⟨hA,hW.trans hw,hv.trans (mul_le_mul_of_nonneg_left hw (mul_nonneg hav hA)),
    hj.trans (mul_le_mul_of_nonneg_left hw (mul_nonneg haj hA))⟩

end SphericalCovering.AngularLoss.Exterior.C16.Cone
