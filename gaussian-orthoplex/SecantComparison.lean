module

public import SecantMass

@[expose] public section
open MeasureTheory Set

namespace GaussianOrthoplex.Secant
noncomputable section

variable {t s : ℝ} {H : ℝ → ℝ}

private def dev (t c : ℝ) (f : ℝ → ℝ) (x : ℝ) := (x * (x + t) - c) * f x

private theorem dev_integral {f : ℝ → ℝ} (hi : Integrable f)
    (hk : Integrable (fun x => x * (x + t) * f x)) (c : ℝ) :
    Integrable (dev t c f) ∧ raw t (dev t c f) = moment t f - c * raw t f := by
  have he : dev t c f = fun x => x * (x + t) * f x - c * f x :=
    funext fun _ => sub_mul _ _ _
  rw [he]
  refine ⟨hk.sub (hi.const_mul c), ?_⟩
  rw [raw, integral_sub hk.restrict (hi.const_mul c).restrict, integral_const_mul]
  rfl

theorem Hyp.compare (h : Hyp t H) (hs : s ∈ Icc (-t / 2) (t / 2)) :
    let M := testDensity t H s
    let D := density H
    let c := s * (s + t)
    moment t M - c * raw t M ≤ moment t D - c * raw t D ∧
      (moment t M - c * raw t M = moment t D - c * raw t D →
        D =ᵐ[volume.restrict (Iic t)] M) := by
  intro M D c
  obtain ⟨hiM, heM⟩ := dev_integral (test_integrable H t s) (test_integrable_moment H t s) c
  obtain ⟨hiD, heD⟩ := dev_integral h.integrable h.integrable_moment c
  have hle : dev t c M ≤ᵐ[volume.restrict (Iic t)] dev t c D := by
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    have hx' := h.sign hs (show x ≤ t from hx)
    rw [mul_sub] at hx'
    exact sub_nonneg.mp hx'
  dsimp only [M, D]
  rw [← heM, ← heD]
  refine ⟨integral_mono_ae hiM.restrict hiD.restrict hle, ?_⟩
  intro he
  have heq := (integral_eq_iff_of_ae_le hiM.restrict hiD.restrict hle).mp he
  filter_upwards [heq, (volume.restrict (Iic t)).ae_ne s,
    (volume.restrict (Iic t)).ae_ne (-t - s)] with x hval hx hy
  have hne : x * (x + t) - c ≠ 0 := by
    rw [show x * (x + t) - c = (x - s) * (x - (-t - s)) by dsimp [c]; ring]
    exact mul_ne_zero (sub_ne_zero.mpr hx) (sub_ne_zero.mpr hy)
  exact mul_left_cancel₀ hne hval.symm

private theorem objective_identity {q : ℝ} (hq : 0 < q) (r m z : ℝ) :
    q * ((m - 2 * r * z) / q + r * (z / q) ^ 2) = m - r * (2 - z / q) * z := by
  field_simp
  ring

theorem test_objective (H : ℝ → ℝ) (ht : 0 < t) (hb : -t - s ≤ t) :
    let M := testDensity t H s
    let q := tiltIntegral t 0 (fun _ => 1)
    let r := tiltMean t 0 (fun x => x ^ 2)
    q * intervalObjective t (-t - s) (tiltSec t H s) =
      moment t M - r * (2 - raw t M / q) * raw t M := by
  intro M q r
  have he : raw t (dev t (2 * r) M) =
      ∫ x in (-t - s)..t, (x * (x + t) - 2 * r) * intervalWeight t (tiltSec t H s) x := by
    unfold dev M
    rw [test_mul H t s (fun x => x * (x + t) - 2 * r), test_integral hb]
  dsimp only [M] at he
  rw [(dev_integral (test_integrable H t s) (test_integrable_moment H t s) (2 * r)).2] at he
  dsimp only [r] at he
  rw [intervalObjective, ← he, ← test_mass H hb]
  exact objective_identity (tiltIntegral_one_pos 0 ht) r (moment t M) (raw t M)

theorem rigid (hb : -t - s = -t) (hl : tiltSec t H s = 0)
    (he : density H =ᵐ[volume.restrict (Iic t)] testDensity t H s) :
    H =ᵐ[volume.restrict (Iic t)] (Icc (-t) t).indicator (fun _ => (1 : ℝ)) := by
  filter_upwards [he] with x hx
  apply mul_left_cancel₀ (tiltWeight_pos 0 x).ne'
  change density H x = _
  rw [hx, testDensity, hb, hl]
  by_cases hmem : x ∈ Icc (-t) t <;> simp [hmem, intervalWeight]

end
end GaussianOrthoplex.Secant
