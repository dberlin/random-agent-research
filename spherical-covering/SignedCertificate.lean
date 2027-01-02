module

public import SignedRegularMoments
public import Mathlib.Topology.ContinuousMap.Weierstrass

@[expose] public section
noncomputable section
namespace SphericalCovering.SignedRegularMoments
open Real SignedRegularCone AngularLoss

/-! # Completeness of the polynomial majorant test

A strict expectation bound leaves a uniform gap after multiplication by
the tilt, since its minimum on `[1,p]` is positive. Approximating halfway
inside that gap gives a polynomial with slack in both certificate tests. -/

variable {p : ℕ} {K B : ℝ} {f : ℝ → ℝ}
local notation "I" => Set.Icc (1:ℝ) (p:ℝ)

theorem Certificate.strict (h : Range p K) (hf : ContinuousOn f I)
    (hlt : expect p K f < B) :
    ∃ P : Polynomial ℝ, (∀ v ∈ I, weight p K v * (f v-B) < P.eval v) ∧ score p P < 0 := by
  obtain ⟨b,hb,hB⟩ := exists_between hlt
  have hw : 0 < weight p K p := by
    unfold weight
    exact rpow_pos_of_pos (add_pos_of_pos_of_nonneg h.ha
      (div_nonneg (mul_nonneg h.hd.le h.hp.le) h.hp.le)) _
  let ε := weight p K p * (B-b)/2
  have hε : 0 < ε := half_pos (mul_pos hw (sub_pos.mpr hB))
  have hc : ContinuousOn (fun v => weight p K v * (f v-(B+b)/2)) I :=
    (weight_cont h).mul (hf.sub continuousOn_const)
  obtain ⟨P,hP⟩ := exists_polynomial_near_of_continuousOn _ _ _ hc ε hε
  have hs (v : ℝ) (hv : v ∈ I) : weight p K v * (f v-B) < P.eval v ∧
      P.eval v < weight p K v * (f v-b) := by
    have hv' := weight_anti h hv (show (p:ℝ) ∈ I from ⟨hv.1.trans hv.2,le_rfl⟩) hv.2
    have he := mul_le_mul_of_nonneg_right hv' (sub_nonneg.mpr hB.le)
    obtain ⟨ha,hc'⟩ := abs_lt.mp (hP v hv)
    unfold ε at ha hc'
    constructor <;> linarith only [he,ha,hc']
  refine ⟨P,fun v hv => (hs v hv).1,?_⟩
  have hp : Continuous P.eval := continuous_iff_continuousAt.mpr fun x =>
    (P.hasDerivAt x).continuousAt
  have hd : ContinuousOn (fun v => f v-b) I := hf.sub continuousOn_const
  have hm := J_mono h (g := fun v => weight p K v * (f v-b)) hp.continuousOn
    ((weight_cont h).mul hd) (fun v hv => (hs v hv).2.le)
  rw [score_eq h] at hm
  apply hm.trans_lt
  apply lt_of_mul_lt_mul_left _ (radialConstant_pos p).le
  rw [← tilt_law h hd,sub h hf continuousOn_const,const h,mul_zero]
  exact mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg h.mass_pos (sub_neg.mpr hb))

theorem Certificate.of_lt (h : Range p K) (hf : ContinuousOn f I)
    (hlt : expect p K f < B) : Nonempty (Certificate p K f B) := by
  obtain ⟨P,hP,hs⟩ := Certificate.strict h hf hlt
  exact ⟨P,fun v hv => (hP v hv).le,hs.le⟩

end SphericalCovering.SignedRegularMoments
