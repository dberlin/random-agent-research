module

public import PachGaussianDensity

@[expose] public section
noncomputable section
namespace PachSelection.Orthant

open MeasureTheory Real Module
open scoped Pointwise
variable {ι : Type} [Fintype ι]

/-- Unit-ball section of a cone, using the Euclidean quadratic form rather
than the sup norm on the coordinate space. -/
def cap (s : Set (ι → ℝ)) := {x | x ∈ s ∧ x ⬝ᵥ x < 1}

def radialSet (s : Set (ι → ℝ)) : Prop := ∀ (r : ℝ), 0 < r → ∀ x, r • x ∈ s ↔ x ∈ s

lemma cap_scale {s : Set (ι → ℝ)} (hs : radialSet s) {r : ℝ} (hr : 0 < r) :
    {x | x ∈ s ∧ x ⬝ᵥ x < r^2} = r • cap s := by
  ext x
  constructor
  · rintro ⟨hx,hq⟩
    refine ⟨r⁻¹ • x, ⟨(hs _ (inv_pos.mpr hr) _).mpr hx, ?_⟩, smul_inv_smul₀ hr.ne' x⟩
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
      inv_pow, inv_mul_lt_iff₀ (by positivity), mul_one]
    exact hq
  · rintro ⟨y,⟨hy,hq⟩,rfl⟩
    refine ⟨(hs _ hr _).mpr hy, ?_⟩
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq]
    exact mul_lt_of_lt_one_right (by positivity) hq

lemma gaussian_level {s : Set (ι → ℝ)} (hs : radialSet s) {t : ℝ} (ht : 0 < t) :
    volume.real {x | t < s.indicator (fun y => exp (-(y ⬝ᵥ y)/2)) x} =
      (if t < 1 then √(-2*log t) ^ Fintype.card ι else 0) * volume.real (cap s) := by
  by_cases h : t < 1
  · let r := √(-2 * log t)
    have hr : 0 < -2 * log t := mul_pos_of_neg_of_neg (by norm_num) (log_neg ht h)
    have he : {x | t < s.indicator (fun y => exp (-(y ⬝ᵥ y)/2)) x} = r • cap s := by
      rw [← cap_scale hs (sqrt_pos.mpr hr)]
      ext x
      simp only [Set.mem_ofPred_eq, sq_sqrt hr.le]
      by_cases hx : x ∈ s
      · rw [Set.indicator_of_mem hx, and_iff_right hx, ← log_lt_log_iff ht (exp_pos _), log_exp]
        constructor <;> intro h₁ <;> linarith only [h₁]
      · simp [hx,ht.not_gt]
    rw [he, ite_eq_left h, Measure.real, Measure.addHaar_smul_of_nonneg volume (sqrt_pos.mpr hr).le,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), finrank_fintype_fun_eq_card]
    rfl
  · have he : {x | t < s.indicator (fun y => exp (-(y ⬝ᵥ y)/2)) x} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro x
      change ¬t < s.indicator _ x
      apply not_lt_of_ge
      by_cases hx : x ∈ s
      · rw [Set.indicator_of_mem hx]
        have hx' : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
        exact (exp_le_one_iff.mpr (by linarith)).trans (not_lt.mp h)
      · rw [Set.indicator_of_notMem hx]; exact ht.le
    rw [he, ite_eq_right h, zero_mul, measureReal_empty]

/-- Radial integration by layer cake. The constant of proportionality does
not depend on the angular constraints. -/
theorem cone_volume (ι : Type) [Fintype ι] :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ s : Set (ι → ℝ), MeasurableSet s → radialSet s →
      (iid ι).real s = c * volume.real (cap s) := by
  let a := (√(2*π))⁻¹ ^ Fintype.card ι
  let f (x : ι → ℝ) := exp (-(x ⬝ᵥ x)/2)
  let g (t : ℝ) := if t < 1 then √(-2*log t) ^ Fintype.card ι else 0
  have ha : 0 < a := by unfold a; positivity
  have hf : Integrable f := by
    have he : f = fun x : ι → ℝ => a⁻¹ * density x := by
      funext x
      rw [density_eq]
      exact (inv_mul_cancel_left₀ ha.ne' (f x)).symm
    rw [he]
    exact density_integrable.const_mul _
  refine ⟨a * ∫ t in Set.Ioi 0, g t, mul_nonneg ha.le (integral_nonneg fun _ =>
    ite_nonneg (by positivity) le_rfl), ?_⟩
  intro s hm hs
  have hp : 0 ≤ᵐ[volume] s.indicator f := ae_of_all _ fun x =>
    Set.indicator_nonneg (fun _ _ => (exp_pos _).le) _
  have he : (fun x : ι → ℝ => s.indicator (1 : (ι → ℝ) → ℝ) x * exp (-(x ⬝ᵥ x)/2)) =
      s.indicator f := by
    funext x
    by_cases hx : x ∈ s <;> simp [hx,f]
  rw [← integral_indicator_one hm, integral_iid, he, (hf.indicator hm).integral_eq_integral_meas_lt hp,
    mul_assoc, ← integral_mul_const]
  apply congrArg (fun z => a*z)
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  exact gaussian_level hs ht

end PachSelection.Orthant
