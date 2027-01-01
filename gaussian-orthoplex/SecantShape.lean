module

public import TiltIntervalDefs

@[expose] public section
open Set MeasureTheory Real

namespace GaussianOrthoplex.Secant
noncomputable section

structure Hyp (t : ℝ) (H : ℝ → ℝ) : Prop where
  threshold : 0 < t
  meas : Measurable H
  nn : ∀ x, 0 ≤ H x
  trace : H t = 1
  inside : Icc (-t / 2) (t / 2) ⊆ interior {x | 0 < H x}
  conc : ConcaveOn ℝ {x | 0 < H x} (fun x => log (H x))

variable {t s x : ℝ} {H : ℝ → ℝ}

theorem concave_log (hc : ∀ a b x y : ℝ, 0 < a → 0 < b → a + b = 1 →
    H x ^ a * H y ^ b ≤ H (a * x + b * y)) :
    ConcaveOn ℝ {x | 0 < H x} (fun x => log (H x)) := by
  refine concaveOn_iff_forall_pos.mpr ⟨convex_iff_forall_pos.mpr ?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    exact lt_of_lt_of_le (mul_pos (rpow_pos_of_pos hx a) (rpow_pos_of_pos hy b))
      (hc a b x y ha hb hab)
  · intro x hx y hy a b ha hb hab
    have hx' := rpow_pos_of_pos (show 0 < H x from hx) a
    have hy' := rpow_pos_of_pos (show 0 < H y from hy) b
    have h := log_le_log (mul_pos hx' hy') (hc a b x y ha hb hab)
    rw [log_mul hx'.ne' hy'.ne', log_rpow hx, log_rpow hy] at h
    exact h

theorem Hyp.pos (h : Hyp t H) (hs : s ∈ Icc (-t / 2) (t / 2)) : 0 < H s :=
  interior_subset (h.inside hs)

theorem Hyp.end_pos (h : Hyp t H) : 0 < H t := h.trace.symm ▸ zero_lt_one

/-- A supporting line at zero controls both tails, including an unbounded support. -/
theorem Hyp.envelope (h : Hyp t H) :
    ∃ c : ℝ, ∀ x : ℝ, H x ≤ exp (log (H 0) + c * x) := by
  have ht := h.threshold
  have h0 : 0 < H 0 := h.pos ⟨by linarith, by linarith⟩
  let f := fun x => log (H x)
  let S := slope f 0 '' {y | 0 < H y ∧ 0 < y}
  have hn : S.Nonempty := ⟨_, t, ⟨h.end_pos, ht⟩, rfl⟩
  have hu (x : ℝ) (hp : 0 < H x) (hx : x < 0) : ∀ y ∈ S, y ≤ slope f 0 x := by
    rintro _ ⟨y, ⟨hy, hy'⟩, rfl⟩
    exact h.conc.slope_anti h0 ⟨hp, hx.ne⟩ ⟨hy, hy'.ne'⟩ (hx.trans hy').le
  have hb : BddAbove S := ⟨_, hu (-t / 2) (h.pos ⟨le_rfl, by linarith⟩) (by linarith)⟩
  refine ⟨sSup S, fun x => ?_⟩
  rcases (h.nn x).eq_or_lt with he | hp
  · rw [← he]; exact (exp_pos _).le
  rw [← log_le_log_iff hp (exp_pos _), log_exp]
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have hi := csSup_le hn (hu x hp hx)
    rw [slope_def_field, sub_zero, le_div_iff_of_neg hx] at hi
    change f x ≤ f 0 + _
    linarith only [hi]
  · simp [hx]
  · have hi : slope f 0 x ≤ sSup S := le_csSup hb ⟨x, ⟨hp, hx⟩, rfl⟩
    rw [slope_def_field, sub_zero, div_le_iff₀ hx] at hi
    change f x ≤ f 0 + _
    linarith only [hi]

def tiltSec (t : ℝ) (H : ℝ → ℝ) (s : ℝ) : ℝ := log (H s) / (s - t)

def testDensity (t : ℝ) (H : ℝ → ℝ) (s : ℝ) : ℝ → ℝ :=
  (Icc (-t - s) t).indicator (intervalWeight t (tiltSec t H s))

theorem Hyp.continuous_tiltSec (h : Hyp t H) :
    ContinuousOn (tiltSec t H) (Icc (-t / 2) (t / 2)) := by
  refine (h.conc.continuousOn_interior.mono h.inside).div
    (continuous_id.continuousOn.sub continuousOn_const) ?_
  intro s hs
  exact sub_ne_zero.mpr (show s < t by linarith [hs.2, h.threshold]).ne

theorem Hyp.anti (h : Hyp t H) (hx : 0 < H x) (hs : 0 < H s) (hxs : x ≤ s) (hst : s < t) :
    tiltSec t H s ≤ tiltSec t H x := by
  have hi := h.conc.antitoneOn_slope_lt h.end_pos ⟨hx, hxs.trans_lt hst⟩ ⟨hs, hst⟩ hxs
  simpa only [slope_def_field, h.trace, log_one, sub_zero, tiltSec] using hi

theorem Hyp.below (h : Hyp t H) (hs : 0 < H s) (hxs : x ≤ s) (hst : s < t) :
    tiltWeight 0 x * H x ≤ intervalWeight t (tiltSec t H s) x := by
  apply mul_le_mul_of_nonneg_left _ (tiltWeight_pos 0 x).le
  rcases (h.nn x).eq_or_lt with he | hp
  · rw [← he]; exact (exp_pos _).le
  rw [← log_le_log_iff hp (exp_pos _), log_exp]
  exact (le_div_iff_of_neg (sub_neg.mpr (hxs.trans_lt hst))).mp (h.anti hp hs hxs hst)

theorem Hyp.above (h : Hyp t H) (hs : 0 < H s) (hsx : s ≤ x) (hxt : x ≤ t) :
    intervalWeight t (tiltSec t H s) x ≤ tiltWeight 0 x * H x := by
  apply mul_le_mul_of_nonneg_left _ (tiltWeight_pos 0 x).le
  rcases hxt.eq_or_lt with rfl | hxt
  · simp [h.trace]
  have hp : 0 < H x := h.conc.1.ordConnected.out hs h.end_pos ⟨hsx, hxt.le⟩
  rw [← log_le_log_iff (exp_pos _) hp, log_exp]
  exact (div_le_iff_of_neg (sub_neg.mpr hxt)).mp (h.anti hs hp hsx hxt)

theorem Hyp.initial (h : Hyp t H) (hxt : x ≤ t) :
    testDensity t H (-t / 2) x ≤ tiltWeight 0 x * H x := by
  unfold testDensity
  by_cases hx : x ∈ Icc (-t - -t / 2) t
  · rw [indicator_of_mem hx]
    exact h.above (h.pos ⟨le_rfl, by linarith [h.threshold]⟩) (by linarith [hx.1]) hxt
  rw [indicator_of_notMem hx]
  exact mul_nonneg (tiltWeight_pos 0 x).le (h.nn x)

theorem Hyp.sign (h : Hyp t H) (hs : s ∈ Icc (-t / 2) (t / 2)) (hxt : x ≤ t) :
    0 ≤ (x * (x + t) - s * (s + t)) * (tiltWeight 0 x * H x - testDensity t H s x) := by
  rw [show x * (x + t) - s * (s + t) = (x - s) * (x - (-t - s)) by ring]
  unfold testDensity
  rcases lt_or_ge x (-t - s) with hx | hx
  · rw [indicator_of_notMem (show x ∉ Icc (-t - s) t from fun h' => hx.not_ge h'.1), sub_zero]
    exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith [hs.1]) (sub_nonpos.mpr hx.le))
      (mul_nonneg (tiltWeight_pos 0 x).le (h.nn x))
  rw [indicator_of_mem (show x ∈ Icc (-t - s) t from ⟨hx, hxt⟩)]
  rcases le_total x s with hxs | hsx
  · exact mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hxs) (sub_nonneg.mpr hx))
      (sub_nonpos.mpr (h.below (h.pos hs) hxs (by linarith [h.threshold, hs.2])))
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hsx) (sub_nonneg.mpr hx))
    (sub_nonneg.mpr (h.above (h.pos hs) hsx hxt))

end
end GaussianOrthoplex.Secant
