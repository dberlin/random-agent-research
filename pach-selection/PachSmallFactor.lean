module

public import PachSmallArc
public import PachTriangleSchur

@[expose] public section
noncomputable section
namespace PachSelection.Orthant
open Real

/-- Separate the linear opposite-edge term, charging the reciprocal only
on decreasing coordinates. -/
def smallCharge (t h d : ℝ) := h*(1-2/π*d) - |h| *(0.010+0.026*t^2) - down h*(0.002+0.038*t^2)

lemma small_linear {t r d z : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hr : |r| ≤ 0.237)
    (hr' : r^2 ≤ 0.051^2 + (0.237*t)^2) (hd : |d| ≤ 0.237)
    (he : |arcsin z-d| ≤ 0.0144+0.0393*t^2) (h : ℝ) :
    smallCharge t h d ≤ h*((1-2/π*arcsin z)/√(1-r^2)) := by
  have ht' : t^2 ≤ 1 := by nlinarith [ht.1,ht.2]
  have hk := two_pi_upper
  have hk₀ : 0 ≤ 2/π := by positivity
  have h₁ : |2/π*(arcsin z-d)| ≤ 0.010+0.026*t^2 := by
    rw [abs_mul,abs_of_nonneg hk₀]
    exact (mul_le_mul hk he (abs_nonneg _) (by norm_num)).trans (by linarith [sq_nonneg t])
  have h₂ : |2/π*arcsin z| ≤ 0.19 := by
    rw [abs_mul,abs_of_nonneg hk₀]
    have h₃ : |arcsin z| ≤ 0.291 := by linarith only [abs_sub_abs_le_abs_sub (arcsin z) d,hd,he,ht']
    exact (mul_le_mul hk h₃ (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨h₃,h₄⟩ := small_reciprocal hr hr'
  have h₅ := abs_le.mp h₂
  have h₆ := abs_le.mp h₁
  rw [show (1-2/π*arcsin z)/√(1-r^2) = (1-2/π*arcsin z)*(1/√(1-r^2)) by ring]
  unfold smallCharge down
  rcases le_total 0 h with h₀|h₀
  · rw [abs_of_nonneg h₀,max_eq_left (neg_nonpos.mpr h₀),zero_mul,sub_zero,← mul_sub]
    apply mul_le_mul_of_nonneg_left _ h₀
    linarith only [h₆.2,mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 1-2/π*arcsin z by linarith [h₅.2])]
  · rw [abs_of_nonpos h₀,max_eq_right (neg_nonneg.mpr h₀),neg_mul,neg_mul,sub_neg_eq_add,
      sub_neg_eq_add,← mul_add,← mul_add]
    apply mul_le_mul_of_nonpos_left _ h₀
    linarith only [h₆.1,mul_le_mul_of_nonneg_left h₄ (show 0 ≤ 1-2/π*arcsin z by linarith [h₅.2]),
      mul_le_mul_of_nonneg_right h₅.1 (show 0 ≤ 0.0015+0.031*t^2 by positivity),sq_nonneg t]

variable {ι : Type} {A : ArrayOn ι} {i j k l : ι}

lemma small_opposite {r x y u v d t : ℝ} (hdg : ∀ p, A p p = 1)
    (hij : A i j = -r) (hki : A k i = -x) (hkj : A k j = -y)
    (hli : A l i = -u) (hlj : A l j = -v) (hkl : A k l = -d)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hr : |r| ≤ 0.237) (hd : |d| ≤ 0.237)
    (hx : x ≤ 0.051) (hy : y ≤ 0.051) (hu : u ≤ 0.051) (hv : v ≤ 0.051)
    (hs : down x + down y + down u + down v ≤ 0.237*t) :
    |arcsin (opposite A i j k l)-d| ≤ 0.0144+0.0393*t^2 := by
  obtain ⟨h₁,h₂⟩ := small_variance (t := t) hr hx hy (by linarith [down_nonneg u,down_nonneg v])
  obtain ⟨h₃,h₄⟩ := small_variance (t := t) hr hu hv (by linarith [down_nonneg x,down_nonneg y])
  obtain ⟨h₅,h₆⟩ := small_sqrt h₁ h₂ h₃ h₄ ht
  rw [opposite_formula hdg hij hki hkj hli hlj hkl]
  exact small_arc hd (small_correction hr hx hy hu hv hs) h₅ h₆ ht

end PachSelection.Orthant
