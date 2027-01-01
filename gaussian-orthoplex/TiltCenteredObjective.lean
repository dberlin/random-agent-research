module

public import TiltCenterInterval
public import TiltQuadratic

@[expose] public section
namespace GaussianOrthoplex

private theorem shifted_quadratic (h m α t r : ℝ) :
    tiltIntegral h α (fun x => (x + m) * (x + m + t) - 2 * r) =
      tiltIntegral h α (fun x => x ^ 2) + (2 * m + t) * tiltIntegral h α (fun x => x) +
        (m * (m + t) - 2 * r) * tiltIntegral h α (fun _ => 1) := by
  have he : (fun x : ℝ => (x + m) * (x + m + t) - 2 * r) =
      (fun x => 1 * x ^ 2 - -(2 * m + t) * x + (m * (m + t) - 2 * r)) := by
    funext x
    ring
  rw [he]
  unfold tiltIntegral
  rw [integral_quadratic_mul h 1 (-(2 * m + t)) (m * (m + t) - 2 * r) (continuous_tiltWeight α)]
  simp only [one_mul, neg_mul, sub_neg_eq_add]

private theorem shifted_normalize {A C Z Q : ℝ} (V M p q r : ℝ)
    (hz : 0 < Z) (hq : 0 < Q) (ha : A * Q = C * Z) :
    C * (V + p * M + q * Z) / Q + r * A ^ 2 = A * (V / Z + p * (M / Z) + q + r * A) := by
  have hc : C = A * Q / Z := (eq_div_iff hz.ne').mpr ha.symm
  rw [hc]
  field_simp

theorem intervalObjective_shift {t b l h m α : ℝ} (ht : 0 < t) (hh : 0 < h)
    (htm : t = h + m) (hbm : b = -h + m) (hl : l = α + m) :
    intervalObjective t b l = intervalA t b l * (tiltMean h α (fun x => x ^ 2) +
      (2 * m + t) * tiltMean h α (fun x => x) + (m * (m + t) - 2 * tiltMean t 0 (fun x => x ^ 2)) +
      tiltMean t 0 (fun x => x ^ 2) * intervalA t b l) := by
  have ha := intervalA_shift ht htm hbm hl
  subst t b l
  unfold intervalObjective
  rw [intervalIntegral_shift h m α (fun x => x * (x + (h + m)) -
    2 * tiltMean (h + m) 0 (fun y => y ^ 2)), shifted_quadratic]
  exact shifted_normalize _ _ _ _ _ (tiltIntegral_one_pos α hh) (tiltIntegral_one_pos 0 ht) ha

end GaussianOrthoplex
