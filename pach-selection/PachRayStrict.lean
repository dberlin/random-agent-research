module

public import PachRayDensity

@[expose] public section
noncomputable section
namespace PachSelection.Orthant
open MeasureTheory Matrix Real Finset Filter
variable {κ : Type} [Fintype κ] {B C : Matrix κ κ ℝ}

lemma mask_dichotomy (x : κ → ℝ) : positiveMask x = 0 ∨ (positiveMask x = 1 ∧ ∀ i, 0 < x i) := by
  by_cases h : ∀ i, 0 < x i
  · exact Or.inr ⟨by simp [positiveMask,h],h⟩
  push Not at h
  obtain ⟨i,hi⟩ := h
  classical
  left
  unfold positiveMask
  exact prod_eq_zero (mem_univ i) (ite_eq_right (not_lt.mpr hi))

lemma quadratic_strict (h : ∀ i j, B i j ≤ C i j) (he : ∃ i j, B i j < C i j)
    {x : κ → ℝ} (hx : ∀ i, 0 < x i) : x ⬝ᵥ (B *ᵥ x) < x ⬝ᵥ (C *ᵥ x) := by
  obtain ⟨i,j,hij⟩ := he
  have h' (a b : κ) : B a b * x b ≤ C a b * x b := mul_le_mul_of_nonneg_right (h a b) (hx b).le
  unfold mulVec dotProduct
  apply sum_lt_sum
  · exact fun a _ => mul_le_mul_of_nonneg_left (sum_le_sum fun b _ => h' a b) (hx a).le
  · exact ⟨i,mem_univ _,mul_lt_mul_of_pos_left (sum_lt_sum (fun b _ => h' i b)
      ⟨j,mem_univ _,mul_lt_mul_of_pos_right hij (hx j)⟩) (hx i)⟩

variable [DecidableEq κ]

lemma ray_integrable (hp : 0 < rayValue B) : Integrable (rayDensity B) volume := by
  apply Integrable.of_integral_ne_zero
  intro he
  rw [rayValue,he,mul_zero] at hp
  exact lt_irrefl _ hp

/-- On the open positive orthant one strictly larger entry gives strict
pointwise decrease. The mask vanishes elsewhere, and its integral is
nonzero, so no null-boundary convention is needed. -/
theorem ray_strict (hb : 0 < rayValue B) (hc : 0 < rayValue C) (hd : C.det ≤ B.det)
    (h : ∀ i j, B i j ≤ C i j) (he : ∃ i j, B i j < C i j) : rayValue C < rayValue B := by
  have hpt (x : κ → ℝ) : rayDensity C x < rayDensity B x ∨ rayDensity C x = 0 ∧ rayDensity B x = 0 := by
    rcases mask_dichotomy x with h₀|⟨h₁,hx⟩
    · exact Or.inr (by simp only [rayDensity,h₀,zero_mul,and_self])
    · left
      rw [rayDensity,rayDensity,h₁,one_mul,one_mul,exp_lt_exp]
      linarith only [quadratic_strict h he hx]
  have hle : rayDensity C ≤ᵐ[volume] rayDensity B := ae_of_all _ fun x =>
    (hpt x).elim (fun hh => hh.le) fun hh => le_of_eq (hh.1.trans hh.2.symm)
  have hi : (∫ x, rayDensity C x) < ∫ x, rayDensity B x := by
    refine lt_of_le_of_ne (integral_mono_ae (ray_integrable hc) (ray_integrable hb) hle) ?_
    intro heq
    have hae := (integral_eq_iff_of_ae_le (ray_integrable hc) (ray_integrable hb) hle).mp heq
    have hz : (∫ x, rayDensity C x) = 0 := by
      refine (integral_congr_ae (g := fun _ => (0:ℝ)) ?_).trans (integral_zero _ _)
      filter_upwards [hae] with x hx
      exact ((hpt x).resolve_left (not_lt.mpr hx.ge)).1
    rw [rayValue,hz,mul_zero] at hc
    exact lt_irrefl _ hc
  have hd' : 0 < √B.det := by
    apply lt_of_le_of_ne (sqrt_nonneg _)
    intro hz
    rw [rayValue,← hz,mul_zero,zero_mul] at hb
    exact lt_irrefl _ hb
  have h₀ : 0 ≤ ∫ x, rayDensity C x := integral_nonneg fun x => by
    rcases mask_dichotomy x with h₁|⟨h₁,_⟩ <;> rw [rayDensity,h₁] <;> positivity
  unfold rayValue
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hd)
    (by positivity)) h₀).trans_lt (mul_lt_mul_of_pos_left hi (by positivity))

end PachSelection.Orthant
