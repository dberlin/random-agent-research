module
public import StripScale

@[expose] public section
namespace CriticalOverlap.Walk
noncomputable section
open Finset
variable {α : Type} [Fintype α] (p : Walk α)

/-- Centering the test at its `F`-weighted mean cancels the reference mass
without any sign or nonzero assumption on the common scale `w`. -/
lemma normalized_test_difference (b : ℕ) (F G H : (Fin b → α) → ℝ) {l w δ : ℝ}
    (hl : 0 < l) (hf : 0 < p.avg b F) (hg : 0 < p.avg b G) (hF : ∀ y, 0 ≤ F y)
    (hh : ∀ y, 0 ≤ H y ∧ H y ≤ l) (hd : p.avg b (fun y => |G y - w * F y|) ≤ δ) :
    |p.avg b (fun y => H y * G y) / p.avg b G / l -
      p.avg b (fun y => H y * F y) / p.avg b F / l| ≤ 2 * δ / p.avg b G := by
  let m := p.avg b (fun y => H y * F y) / p.avg b F
  have hm : 0 ≤ m := by
    apply div_nonneg _ hf.le
    rw [← p.avg_const b 0]
    exact p.avg_mono fun y => mul_nonneg (hh y).1 (hF y)
  have hml : m ≤ l := by
    apply (div_le_iff₀ hf).2
    rw [← p.avg_mul]
    exact p.avg_mono fun y => mul_le_mul_of_nonneg_right (hh y).2 (hF y)
  have sub (f g : (Fin b → α) → ℝ) :
      p.avg b (fun y => f y - g y) = p.avg b f - p.avg b g := by
    simp only [avg, mul_sub, sum_sub_distrib]
  have centered (f : (Fin b → α) → ℝ) :
      p.avg b (fun y => (H y - m) * f y) = p.avg b (fun y => H y * f y) - m * p.avg b f := by
    simp only [sub_mul, sub, avg_mul]
  let D := fun y => (H y - m) * (G y - w * F y)
  have hD : p.avg b D = p.avg b (fun y => H y * G y) - m * p.avg b G := by
    unfold D
    simp only [mul_sub, mul_left_comm (H _ - m) w, sub, avg_mul, centered]
    rw [show m * p.avg b F = p.avg b (fun y => H y * F y) from div_mul_cancel₀ _ hf.ne',
      sub_self, sub_zero]
  have bound : |p.avg b D| ≤ (l + l) * δ := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hd (add_nonneg hl.le hl.le))
    rw [← p.avg_mul]
    unfold avg
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro y _
    rw [abs_mul, abs_of_nonneg (prod_nonneg fun i _ => p.nonneg (y i))]
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ => p.nonneg (y i))
    unfold D
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (hh y).1, abs_of_nonneg hm]
    exact add_le_add (hh y).2 hml
  calc
    _ = |p.avg b D| / p.avg b G / l := by
      have he : p.avg b D / p.avg b G = p.avg b (fun y => H y * G y) / p.avg b G - m := by
        rw [hD, sub_div, mul_div_cancel_right₀ _ hg.ne']
      rw [← sub_div, abs_div, abs_of_pos hl, ← he, abs_div, abs_of_pos hg]
    _ ≤ (l + l) * δ / p.avg b G / l :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right bound hg.le) hl.le
    _ = _ := by field_simp; ring

end
end CriticalOverlap.Walk
