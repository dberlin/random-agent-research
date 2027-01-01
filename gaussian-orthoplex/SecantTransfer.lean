module

public import SecantComparison
public import TiltRadiusBounds

@[expose] public section
open MeasureTheory Set

namespace GaussianOrthoplex.Secant
noncomputable section

private theorem strict_excess {q r c a b u v : ℝ} (hq : 0 < q) (hr : 0 < r)
    (hc : 2 * r < c) (ha : 0 ≤ a) (hab : a < b)
    (hu : r * (2 - a / q) * a ≤ u) (hv : u - c * a ≤ v - c * b) :
    r * (2 - b / q) * b < v := by
  have h1 : 0 < (c - 2 * r) * (b - a) := mul_pos (sub_pos.mpr hc) (sub_pos.mpr hab)
  have h2 : 0 ≤ r * (b - a) * (b + a) * q⁻¹ := by
    have hb := ha.trans hab.le
    have hd := sub_nonneg.mpr hab.le
    positivity
  simp only [div_eq_mul_inv] at hu ⊢
  linarith only [hu, hv, h1, h2]

/-- The interval bound at a single threshold implies the full inequality and rigidity. -/
theorem Hyp.transfer {t : ℝ} {H : ℝ → ℝ} (h : Hyp t H)
    (bound : ∀ b : ℝ, -2 * t ≤ b → b ≤ t / 2 → ∀ l : ℝ,
      0 ≤ intervalObjective t b l ∧ (intervalObjective t b l = 0 → b = -t ∧ l = 0)) :
    let q := tiltIntegral t 0 (fun _ => 1)
    let r := tiltMean t 0 (fun x => x ^ 2)
    let Z := raw t (density H)
    r * (2 - Z / q) * Z ≤ moment t (density H) ∧
      (r * (2 - Z / q) * Z = moment t (density H) →
        H =ᵐ[volume.restrict (Iic t)] (Icc (-t) t).indicator (fun _ => (1 : ℝ))) := by
  intro q r Z
  have ht := h.threshold
  have hq : 0 < q := tiltIntegral_one_pos 0 ht
  obtain ⟨s, hs, hm⟩ := h.mass_match
  have hb : -t - s ≤ t := by linarith [hs.1]
  obtain ⟨hmin, hzero⟩ := bound (-t - s) (by linarith [hs.2]) (by linarith [hs.1]) (tiltSec t H s)
  obtain ⟨hcmp, heq⟩ := h.compare hs
  have hid := test_objective H ht hb
  let M := testDensity t H s
  have htest : r * (2 - raw t M / q) * raw t M ≤ moment t M :=
    sub_nonneg.mp (le_trans (mul_nonneg hq.le hmin) (le_of_eq hid))
  rcases hm with hm | ⟨hhalf, hex⟩
  · have hle : moment t M ≤ moment t (density H) := by
      rw [hm] at hcmp
      change moment t M - s * (s + t) * Z ≤ moment t (density H) - s * (s + t) * Z at hcmp
      linarith only [hcmp]
    have ha : r * (2 - Z / q) * Z ≤ moment t M := by
      change raw t M = Z at hm
      rw [← hm]
      exact htest
    refine ⟨ha.trans hle, fun hz => ?_⟩
    have hval := le_antisymm ha (hle.trans_eq hz.symm)
    have hobj : intervalObjective t (-t - s) (tiltSec t H s) = 0 := by
      have hh : q * intervalObjective t (-t - s) (tiltSec t H s) = 0 := by
        rw [hid, hm]
        exact sub_eq_zero.mpr hval.symm
      exact (mul_eq_zero.mp hh).resolve_left hq.ne'
    obtain ⟨h₁, h₂⟩ := hzero hobj
    apply rigid h₁ h₂
    apply heq
    rw [hm, show moment t (testDensity t H s) = moment t (density H) from hval.symm.trans hz]
  · have hc : 2 * r < s * (s + t) := by
      have hr : r ≤ t ^ 2 / 3 := (tiltMean_zero_sq_bounds ht).2
      rw [hhalf]
      nlinarith only [hr, sq_pos_of_pos ht]
    have ha : 0 ≤ raw t M := by
      refine integral_nonneg fun x => ?_
      by_cases hx : x ∈ Icc (-t - s) t
      · rw [show M x = intervalWeight t (tiltSec t H s) x from indicator_of_mem hx _]
        exact (intervalWeight_pos _ _ _).le
      exact le_of_eq (indicator_of_notMem hx _).symm
    have hlt := strict_excess hq (tiltMean_zero_sq_pos ht) hc ha hex htest hcmp
    exact ⟨hlt.le, fun he => (hlt.ne he).elim⟩

end
end GaussianOrthoplex.Secant
