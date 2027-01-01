module

public import TiltOddSign

@[expose] public section
namespace GaussianOrthoplex

theorem TiltEquilibrium.reflect {h α c : ℝ} (eqn : TiltEquilibrium h α c) :
    TiltEquilibrium h (-α) (-c) := by
  unfold TiltEquilibrium tiltIntegral at *
  have he := intervalIntegral.integral_comp_neg (a := -h) (b := h)
    (fun x => (h ^ 2 - x ^ 2) * (x - -c) * tiltWeight (-α) x)
  rw [neg_neg h] at he
  rw [← he, ← neg_zero, ← eqn, ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only [tiltWeight]
  rw [neg_sq, neg_mul_neg]
  ring

theorem TiltEquilibrium.neg_iff {h α c : ℝ} (eqn : TiltEquilibrium h α c) (hh : 0 < h) :
    c < 0 ↔ α < 0 := by
  simpa only [neg_pos] using eqn.reflect.pos_iff hh

theorem TiltEquilibrium.zero_iff {h α c : ℝ} (eqn : TiltEquilibrium h α c) (hh : 0 < h) :
    c = 0 ↔ α = 0 := by
  constructor
  · intro hc
    rcases lt_trichotomy α 0 with hn | hz | hp
    · exact False.elim (((eqn.neg_iff hh).mpr hn).ne hc)
    · exact hz
    · exact False.elim (((eqn.pos_iff hh).mpr hp).ne' hc)
  · intro hα
    rcases lt_trichotomy c 0 with hn | hz | hp
    · exact False.elim (((eqn.neg_iff hh).mp hn).ne hα)
    · exact hz
    · exact False.elim (((eqn.pos_iff hh).mp hp).ne' hα)

theorem TiltEquilibrium.lower {h α c : ℝ} (eqn : TiltEquilibrium h α c) (hh : 0 < h) :
    -h < c := by
  by_contra! hc
  have hp : 0 < tiltIntegral h α (fun x => (h ^ 2 - x ^ 2) * (x - c)) := by
    unfold tiltIntegral tiltWeight
    refine intervalIntegral.integral_pos (by linarith) (by fun_prop) (fun x hx => ?_)
      ⟨0, ⟨by linarith, hh.le⟩, ?_⟩
    · exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (sq_le_sq' hx.1.le hx.2))
        (sub_nonneg.mpr (hc.trans hx.1.le))) (Real.exp_pos _).le
    · exact mul_pos (mul_pos (by simpa using sq_pos_of_pos hh) (by linarith)) (Real.exp_pos _)
  exact hp.ne' eqn

theorem TiltEquilibrium.abs_lt {h α c : ℝ} (eqn : TiltEquilibrium h α c) (hh : 0 < h) :
    |c| < h :=
  _root_.abs_lt.mpr ⟨eqn.lower hh, neg_lt_neg_iff.mp (eqn.reflect.lower hh)⟩

end GaussianOrthoplex
