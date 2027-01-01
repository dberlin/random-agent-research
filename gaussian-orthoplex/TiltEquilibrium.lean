module

public import TiltRadiusComparison

@[expose] public section
namespace GaussianOrthoplex

/-- The midpoint form of the tilt-stationarity equation, with `c = -3m`. -/
def TiltEquilibrium (h α c : ℝ) : Prop :=
  tiltIntegral h α (fun x => (h ^ 2 - x ^ 2) * (x - c)) = 0

theorem tiltIntegral_sub (h α : ℝ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    tiltIntegral h α (fun x => f x - g x) = tiltIntegral h α f - tiltIntegral h α g := by
  unfold tiltIntegral
  simp_rw [sub_mul]
  exact intervalIntegral.integral_sub ((hf.fun_mul (continuous_tiltWeight α)).intervalIntegrable _ _)
    ((hg.fun_mul (continuous_tiltWeight α)).intervalIntegrable _ _)

theorem tiltIntegral_const_mul (h α k : ℝ) (f : ℝ → ℝ) :
    tiltIntegral h α (fun x => k * f x) = k * tiltIntegral h α f := by
  unfold tiltIntegral
  simp_rw [mul_assoc]
  exact intervalIntegral.integral_const_mul k _

theorem tiltIntegral_const (h α c : ℝ) :
    tiltIntegral h α (fun _ => c) = c * tiltIntegral h α (fun _ => 1) := by
  simpa only [mul_one] using tiltIntegral_const_mul h α c (fun _ => 1)

theorem tiltIntegral_parabola_pos (α : ℝ) {h : ℝ} (hh : 0 < h) :
    0 < tiltIntegral h α (fun x => h ^ 2 - x ^ 2) := by
  have hc : Continuous (fun x => (h ^ 2 - x ^ 2) * tiltWeight α x) := by
    unfold tiltWeight
    fun_prop
  refine intervalIntegral.integral_pos (by linarith) hc.continuousOn (fun x hx => ?_)
    ⟨0, ⟨by linarith, hh.le⟩, ?_⟩
  · exact mul_nonneg (sub_nonneg.mpr (sq_le_sq' hx.1.le hx.2)) (tiltWeight_pos α x).le
  · exact mul_pos (by simpa using sq_pos_of_pos hh) (tiltWeight_pos α 0)

theorem tiltMean_sq_lt_radius (α : ℝ) {h : ℝ} (hh : 0 < h) :
    tiltMean h α (fun x => x ^ 2) < h ^ 2 := by
  have hp := tiltIntegral_parabola_pos α hh
  rw [tiltIntegral_sub h α (f := fun _ => h ^ 2) (g := fun x => x ^ 2)
    continuous_const (by fun_prop), tiltIntegral_const] at hp
  exact (div_lt_iff₀ (tiltIntegral_one_pos α hh)).mpr (sub_pos.mp hp)

theorem TiltEquilibrium.weighted_first {h α c : ℝ} (eqn : TiltEquilibrium h α c) :
    tiltIntegral h α (fun x => (h ^ 2 - x ^ 2) * x) =
      c * tiltIntegral h α (fun x => h ^ 2 - x ^ 2) := by
  have he : (fun x : ℝ => (h ^ 2 - x ^ 2) * (x - c)) =
      (fun x => (h ^ 2 - x ^ 2) * x - c * (h ^ 2 - x ^ 2)) := by funext x; ring
  unfold TiltEquilibrium at eqn
  rw [he, tiltIntegral_sub h α (f := fun x => (h ^ 2 - x ^ 2) * x)
    (g := fun x => c * (h ^ 2 - x ^ 2)) (by fun_prop) (by fun_prop),
    tiltIntegral_const_mul] at eqn
  exact sub_eq_zero.mp eqn

end GaussianOrthoplex
