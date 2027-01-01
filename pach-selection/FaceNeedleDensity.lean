module

public import FaceNeedleAffine

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Needle
open Set Real MeasureTheory

/-- Positive and reflected negative halves after the sine substitution. -/
def density (r c : ℝ) := (Ioc 0 r).indicator (fun x => 1+c*x/√(1-x^2))

def cutoff (B c k : ℝ) := min B (√(1-(c/k)^2))

variable {A B c k x : ℝ}

lemma root_pos {r : ℝ} (hr : r < 1) (hx : x ∈ Ioc (0:ℝ) r) : 0 < √(1-x^2) := by
  apply Real.sqrt_pos.mpr
  nlinarith only [hx.1,hx.2.trans_lt hr]

lemma coefficient_upper (hk : 0 < k) (hB : B < 1)
    (hx : x ∈ Ioc (0:ℝ) B) (hx' : x ≤ √(1-(c/k)^2)) : c*x/√(1-x^2) ≤ k*x := by
  have h : 0 ≤ 1-(c/k)^2 := by
    by_contra! he
    rw [Real.sqrt_eq_zero_of_nonpos he.le] at hx'
    exact hx.1.not_ge hx'
  have hs := pow_le_pow_left₀ hx.1.le hx' 2
  rw [Real.sq_sqrt h] at hs
  have ht : c/k ≤ √(1-x^2) := Real.le_sqrt_of_sq_le (by linarith only [hs])
  have he := (div_le_iff₀ hk).mp ht
  rw [div_le_iff₀ (root_pos hB hx)]
  linarith only [mul_le_mul_of_nonneg_right he hx.1.le]

lemma positive_crossing (hc : 0 ≤ c) (hk : 0 < k) (hB : B < 1) (hbk : B ≤ 1/k) (x : ℝ) :
    0 ≤ (x-cutoff B c k)*(affine (1/k) (-k) x-density B (-c) x) := by
  by_cases hx : x ∈ Ioc (0:ℝ) B
  · have hx₁ : x ∈ Ioc (0:ℝ) (1/k) := ⟨hx.1,hx.2.trans hbk⟩
    rw [density,affine,indicator_of_mem hx,indicator_of_mem hx₁,neg_mul,neg_mul,neg_div]
    rcases le_total x (√(1-(c/k)^2)) with ht|ht
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (le_min hx.2 ht))
        (by linarith only [coefficient_upper hk hB hx ht])
    have he : 1-(c/k)^2 ≤ x^2 := (Real.sqrt_le_iff.mp ht).2
    have hs : √(1-x^2) ≤ c/k := Real.sqrt_le_iff.mpr ⟨div_nonneg hc hk.le,by linarith only [he]⟩
    have hl : k*x ≤ c*x/√(1-x^2) := by
      rw [le_div_iff₀ (root_pos hB hx)]
      linarith only [mul_le_mul_of_nonneg_right ((le_div_iff₀ hk).mp hs) hx.1.le]
    exact mul_nonneg (sub_nonneg.mpr ((min_le_right _ _).trans ht)) (by linarith only [hl])
  rw [density,indicator_of_notMem hx,sub_zero,affine]
  by_cases hx₁ : x ∈ Ioc (0:ℝ) (1/k)
  · rw [indicator_of_mem hx₁]
    have hb : B < x := lt_of_not_ge (fun he => hx ⟨hx₁.1,he⟩)
    exact mul_nonneg (sub_nonneg.mpr ((min_le_left _ _).trans hb.le))
      (by linarith only [(le_div_iff₀ hk).mp hx₁.2])
  rw [indicator_of_notMem hx₁,mul_zero]

lemma negative_crossing (hk : 0 < k) (hc : 0 ≤ c) (hA : A < 1) (h : c/k ≤ √(1-A^2)) (x : ℝ) :
    0 ≤ (x-1/(2*k))*(density A c x-affine (1/(2*k)) k x) := by
  by_cases hx : x ∈ Ioc (0:ℝ) A
  · rw [density,indicator_of_mem hx,affine]
    by_cases he : x ∈ Ioc (0:ℝ) (1/(2*k))
    · rw [indicator_of_mem he]
      have hs := h.trans (Real.sqrt_le_sqrt (sub_le_sub_left (pow_le_pow_left₀ hx.1.le hx.2 2) 1))
      have hh : c*x/√(1-x^2) ≤ k*x := by
        rw [div_le_iff₀ (root_pos hA hx)]
        linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hk).mp hs) hx.1.le]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr he.2) (by linarith only [hh])
    rw [indicator_of_notMem he,sub_zero]
    have hv := hx.1
    exact mul_nonneg (sub_nonneg.mpr (le_of_not_ge (fun h' => he ⟨hv,h'⟩))) (by positivity)
  rw [density,indicator_of_notMem hx,affine]
  by_cases he : x ∈ Ioc (0:ℝ) (1/(2*k))
  · rw [indicator_of_mem he]
    have hv := he.1
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr he.2) (sub_nonpos.mpr (by positivity))
  rw [indicator_of_notMem he,sub_self,mul_zero]

lemma reflection_crossing (hc : 0 ≤ c) (h : A ≤ B) (hB : B < 1) (he : c*B ≤ √(1-B^2)) (x : ℝ) :
    0 ≤ (x-A)*(density B (-c) x-density A c x) := by
  by_cases hx : x ∈ Ioc (0:ℝ) B
  · rw [density,density,indicator_of_mem hx,neg_mul,neg_div]
    by_cases hA : x ∈ Ioc (0:ℝ) A
    · rw [indicator_of_mem hA]
      have hp : 0 ≤ c*x/√(1-x^2) := div_nonneg (mul_nonneg hc hx.1.le) (sqrt_nonneg _)
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hA.2) (by linarith only [hp])
    rw [indicator_of_notMem hA,sub_zero]
    have hp : c*x/√(1-x^2) ≤ 1 := by
      apply (div_le_one (root_pos hB hx)).mpr
      exact (mul_le_mul_of_nonneg_left hx.2 hc).trans (he.trans
        (sqrt_le_sqrt (sub_le_sub_left (pow_le_pow_left₀ hx.1.le hx.2 2) 1)))
    exact mul_nonneg (sub_nonneg.mpr (le_of_not_ge (fun h' => hA ⟨hx.1,h'⟩))) (by linarith only [hp])
  have ha : x ∉ Ioc (0:ℝ) A := fun h' => hx ⟨h'.1,h'.2.trans h⟩
  rw [density,density,indicator_of_notMem hx,indicator_of_notMem ha,sub_self,mul_zero]

end PachSelection.Orthant.Needle
