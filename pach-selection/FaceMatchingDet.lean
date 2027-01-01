module

public import FaceMatchingDelta

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Matching

variable {s a A b B c C : ℝ}

lemma delta_rotate (a A b B c C : ℝ) : delta b B c C a A = delta a A b B c C := by
  unfold delta; ring

lemma Box.delta_of_neg (w : Box s a A b B c C) (ha : a+A ≤ 0) : 0 < delta a A b B c C := by
  rcases le_total A a with h|h
  · exact w.delta_negative ha h
  rw [← delta_swap]
  exact w.swap.delta_negative (by linarith only [ha]) h

lemma Box.abs_of_pos (w : Box s a A b B c C) (ha : 0 < a+A) : |a| ≤ 0.25 :=
  abs_le.mpr ⟨by linarith only [ha,w.swap.limits.2],by linarith only [w.limits.2]⟩

lemma small_pair {x y : ℝ} (hx : |x| ≤ 0.25) (hy : |y| ≤ 0.25) : |x*y| ≤ 0.25^2 := by
  rw [abs_mul,sq]; exact mul_le_mul hx hy (abs_nonneg _) (by norm_num)

lemma minor_quarter {x y z : ℝ} (hx : |x| ≤ 0.25) (hy : |y| ≤ 0.25) (hz : |z| ≤ 0.25) :
    0.75 ≤ minor x y z := by
  have ht : x*y*z ≤ 0.25^2*0.25 := by
    apply (le_abs_self _).trans
    rw [abs_mul]; exact mul_le_mul (small_pair hx hy) hz (abs_nonneg _) (by norm_num)
  unfold minor
  linarith only [ht,sq_le_sq.mpr (hx.trans (le_abs_self _)),sq_le_sq.mpr (hy.trans (le_abs_self _)),
    sq_le_sq.mpr (hz.trans (le_abs_self _))]

lemma numerator_quarter (ha : |a| ≤ 0.25) (hA : |A| ≤ 0.25) (hb : |b| ≤ 0.25)
    (hB : |B| ≤ 0.25) (hc : |c| ≤ 0.25) (hC : |C| ≤ 0.25) :
    |numerator a A b B c C| ≤ 0.5 := by
  have hp : |(1-a^2)*A| ≤ 0.25 := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ 1-a^2 by linarith only [sq_le_sq.mpr (ha.trans (le_abs_self _))])]
    exact (mul_le_of_le_one_left (abs_nonneg A) (by linarith only [sq_nonneg a])).trans hA
  have hq : |a*(b*B+c*C)| ≤ 0.25*(0.25^2+0.25^2) := by
    rw [abs_mul]
    exact mul_le_mul ha ((abs_add_le _ _).trans (add_le_add (small_pair hb hB) (small_pair hc hC)))
      (abs_nonneg _) (by norm_num)
  unfold numerator
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add hp (small_pair hb hc))) (small_pair hB hC))) hq).trans ?_)
  norm_num

/-- Discharges the determinant input for all three possible signs of
opposite means. No finite test oracle or external arithmetic input. -/
theorem delta_test : DeltaTest := by
  intro s a A b B c C w
  rcases le_or_gt (a+A) 0 with ha|ha
  · exact w.delta_of_neg ha
  rcases le_or_gt (b+B) 0 with hb|hb
  · rw [← delta_rotate]; exact w.rotate.delta_of_neg hb
  rcases le_or_gt (c+C) 0 with hc|hc
  · rw [← delta_rotate,← delta_rotate]; exact w.rotate.rotate.delta_of_neg hc
  have h₁ := w.abs_of_pos ha
  have h₂ := w.swap.abs_of_pos (by linarith only [ha])
  have h₃ := w.rotate.abs_of_pos hb
  have h₄ := w.rotate.swap.abs_of_pos (by linarith only [hb])
  have h₅ := w.rotate.rotate.abs_of_pos hc
  have h₆ := w.rotate.rotate.swap.abs_of_pos (by linarith only [hc])
  have hm := minor_quarter h₁ h₃ h₆
  have hn := minor_quarter h₁ h₅ h₄
  have hp := mul_le_mul hm hn (by norm_num) ((by norm_num : (0:ℝ) ≤ 0.75).trans hm)
  have hq := numerator_quarter h₁ h₂ h₃ h₄ h₅ h₆
  apply pos_of_mul_pos_right _ w.pair.le
  linarith only [hp,sq_le_sq.mpr (hq.trans (le_abs_self _)),minor_product a A b B c C]

end PachSelection.Orthant.Matching
