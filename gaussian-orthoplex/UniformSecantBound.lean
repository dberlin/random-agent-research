module

public import UniformSecantShape
public import UniformInterval

@[expose] public section
open Set MeasureTheory
namespace GaussianOrthoplex.Uniform
open Secant
noncomputable section

private def dev (s : ℝ) (f : ℝ → ℝ) (x : ℝ) := (x * (x + 1) - s * (s + 1)) * f x

private theorem dev_identity {f : ℝ → ℝ} (hi : Integrable f)
    (hk : Integrable (fun x => x * (x + 1) * f x)) (s : ℝ) :
    Integrable (dev s f) ∧ raw 1 (dev s f) = moment 1 f - s * (s + 1) * raw 1 f := by
  have he : dev s f = fun x => x * (x + 1) * f x - s * (s + 1) * f x := funext fun _ => sub_mul _ _ _
  rw [he]
  refine ⟨hk.sub (hi.const_mul _), ?_⟩
  rw [raw, integral_sub hk.restrict (hi.const_mul _).restrict, integral_const_mul]
  rfl

private theorem compare {H : ℝ → ℝ} (h : Hyp 1 H) (hi : Integrable H)
    (hk : Integrable (fun x => x * (x + 1) * H x)) {s : ℝ} (hs : s ∈ Icc (-1 / 2) (1 / 2)) :
    let M := test H s
    moment 1 M - s * (s + 1) * raw 1 M ≤ moment 1 H - s * (s + 1) * raw 1 H ∧
      (moment 1 M - s * (s + 1) * raw 1 M = moment 1 H - s * (s + 1) * raw 1 H →
        H =ᵐ[volume.restrict (Iic 1)] M) := by
  intro M
  obtain ⟨hm, em⟩ := dev_identity (test_integrable H s) (test_moment_integrable H s) s
  obtain ⟨hh, eh⟩ := dev_identity hi hk s
  have hle : dev s M ≤ᵐ[volume.restrict (Iic 1)] dev s H := by
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    have he := sign h hs (show x ≤ 1 from hx)
    rw [mul_sub] at he
    exact sub_nonneg.mp he
  dsimp only [M]
  rw [← em, ← eh]
  refine ⟨integral_mono_ae hm.restrict hh.restrict hle, ?_⟩
  intro he
  have heq := (integral_eq_iff_of_ae_le hm.restrict hh.restrict hle).mp he
  filter_upwards [heq, (volume.restrict (Iic (1 : ℝ))).ae_ne s,
    (volume.restrict (Iic (1 : ℝ))).ae_ne (-1 - s)] with x hval hx hy
  have hne : x * (x + 1) - s * (s + 1) ≠ 0 := by
    rw [show x * (x + 1) - s * (s + 1) = (x - s) * (x - (-1 - s)) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hx) (sub_ne_zero.mpr hy)
  exact mul_left_cancel₀ hne hval.symm

private theorem tail_pointwise {H : ℝ → ℝ} (h : Hyp 1 H) {s : ℝ} (hb : -1 ≤ -1 - s)
    (he : H =ᵐ[volume.restrict (Iic 1)] test H s) {x : ℝ} (hx : x < -1) : H x = 0 := by
  by_contra hn
  have hp := (h.nn x).lt_of_ne (Ne.symm hn)
  have hzero := ae_iff.mp ((ae_restrict_iff' measurableSet_Iic).mp he)
  have hh : volume (Ioo x (-1)) = 0 := by
    refine measure_mono_null ?_ hzero
    intro y hy hcontra
    have hy' : y < -1 := hy.2
    have hev : H y = test H s y := hcontra (show y ≤ 1 by linarith)
    rw [test, indicator_of_notMem (show y ∉ Icc (-1 - s) 1 from
      fun hmem => hy'.not_ge (hb.trans hmem.1))] at hev
    have hpos : 0 < H y := h.conc.1.ordConnected.out hp h.end_pos ⟨hy.1.le, by linarith⟩
    exact hpos.ne' hev
  rw [Real.volume_Ioo] at hh
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hx)).ne' hh

theorem normalized_bound {H : ℝ → ℝ} (h : Hyp 1 H) (hi : Integrable H)
    (hk : Integrable (fun x => x * (x + 1) * H x)) :
    2 * raw 1 H / 3 - raw 1 H ^ 2 / 6 ≤ moment 1 H ∧
      (moment 1 H = 2 * raw 1 H / 3 - raw 1 H ^ 2 / 6 → ∀ x, x < -1 → H x = 0) := by
  obtain ⟨s, hs, hm⟩ := mass_match h hi
  obtain ⟨hc, he⟩ := compare h hi hk hs
  have hb : -1 - s ≤ 1 := by linarith [hs.1]
  have ht := interval_bound (b := -1 - s) (by linarith [hs.2]) (by linarith [hs.1]) (tiltSec 1 H s)
  rw [← test_mass H hb, ← test_cost H hb] at ht
  rcases hm with hm | ⟨hhalf, hex⟩
  · rw [hm] at hc he ht
    have hle := (sub_le_sub_iff_right _).mp hc
    refine ⟨ht.1.trans hle, fun heq x hx => ?_⟩
    have hv := le_antisymm (hle.trans_eq heq) ht.1
    exact tail_pointwise h (ht.2 hv) (he (by rw [hv, heq])) hx
  · have ha : 0 ≤ raw 1 (test H s) := by
      refine integral_nonneg fun x => ?_
      by_cases hx : x ∈ Icc (-1 - s) 1
      · rw [test, indicator_of_mem hx]
        exact (Real.exp_pos _).le
      exact le_of_eq (indicator_of_notMem hx _).symm
    have hp := pow_le_pow_left₀ ha hex.le 2
    rw [hhalf] at hc hex ht hp
    have hlt : 2 * raw 1 H / 3 - raw 1 H ^ 2 / 6 < moment 1 H := by
      linarith only [hc, hex, ht.1, hp]
    exact ⟨hlt.le, fun heq => (hlt.ne' heq).elim⟩

end
end GaussianOrthoplex.Uniform
