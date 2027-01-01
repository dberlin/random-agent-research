module

public import SymmetricTilt

@[expose] public section
namespace GaussianOrthoplex

noncomputable section

def intervalWeight (t l x : ℝ) : ℝ := tiltWeight 0 x * Real.exp (l * (x - t))

def intervalA (t b l : ℝ) : ℝ :=
  (∫ x in b..t, intervalWeight t l x) / tiltIntegral t 0 (fun _ => 1)

def intervalObjective (t b l : ℝ) : ℝ :=
  (∫ x in b..t, (x * (x + t) - 2 * tiltMean t 0 (fun y => y ^ 2)) * intervalWeight t l x) /
    tiltIntegral t 0 (fun _ => 1) + tiltMean t 0 (fun y => y ^ 2) * (intervalA t b l) ^ 2

theorem intervalWeight_pos (t l x : ℝ) : 0 < intervalWeight t l x :=
  mul_pos (tiltWeight_pos 0 x) (Real.exp_pos _)

theorem continuous_intervalWeight (t l : ℝ) : Continuous (intervalWeight t l) := by
  unfold intervalWeight tiltWeight
  fun_prop

theorem intervalA_pos {t b : ℝ} (ht : 0 < t) (hb : b < t) (l : ℝ) : 0 < intervalA t b l := by
  refine div_pos ?_ (tiltIntegral_one_pos 0 ht)
  exact intervalIntegral.integral_pos hb (continuous_intervalWeight t l).continuousOn
    (fun x _ => (intervalWeight_pos t l x).le) ⟨t, ⟨hb.le, le_rfl⟩, intervalWeight_pos t l t⟩

theorem continuous_intervalA (t : ℝ) :
    Continuous (fun p : ℝ × ℝ => intervalA t p.1 p.2) := by
  unfold intervalA intervalWeight tiltWeight
  simp_rw [intervalIntegral.integral_symm t]
  fun_prop

theorem continuous_intervalObjective (t : ℝ) :
    Continuous (fun p : ℝ × ℝ => intervalObjective t p.1 p.2) := by
  have ha := continuous_intervalA t
  unfold intervalObjective intervalWeight tiltWeight
  simp_rw [intervalIntegral.integral_symm t]
  fun_prop

end
end GaussianOrthoplex
