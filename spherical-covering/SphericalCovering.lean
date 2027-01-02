module

public import ComparisonInputs
public import AngularTest
public import BernsteinCone
public import CoefficientChecks
public import ChartExitBounds
public import ChartPartition
public import ChartFixed
public import ChartGraphs
public import ChartHermite
public import ChartMobius
public import ChartFallback
public import AngularAssembly
public import FanTransfer
public import Prekopa
public import RadialEnvelope
public import SimplexEndpoint
public import RegularMono
public import RegularCount
public import SiteCount
public import FrameTest
public import ExteriorRemaining
public import ExteriorSmall
public import ExteriorTable
public import SignedLargeTransfer
public import SignedRegularTable

/-! The covering reduction. The comparison hypotheses in `of_comparisons`
are obligations, not axioms. `UnitCapCover.local_witness` and `Extremal.attains`
are unconditional and do not use them. -/

@[expose] public section

namespace SphericalCovering

open Module Real

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] {v : ι → E} {r : ℝ} {n : ℕ}

omit [FiniteDimensional ℝ E] [Fintype ι] in
private theorem has_site (hc : UnitCapCover v r) (hd : finrank ℝ E = n) (hn : 0 < n) :
    Nonempty ι := by
  have hne : Nontrivial E := Module.nontrivial_of_finrank_pos (hd.symm ▸ hn : 0 < finrank ℝ E)
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hp := norm_pos_iff.mpr hx
  have hu : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  obtain ⟨i, _⟩ := hc.2 _ (Metric.mem_sphere.mpr (by rw [dist_zero_right]; exact hu))
  exact ⟨i⟩

/-- The reciprocal argument and the checked interval table cover the
entire exterior range, including its common endpoint. -/
theorem ExteriorHigh.strict {B : Basis (Fin n) ℝ E}
    (hn : 41 ≤ n) (he : (exteriorCut n : ℝ)*n ≤ 1000*capParameter n r)
    (hs : SignedCondition B r) (hk : 1 < capParameter n r) (hb : ∀ i, ‖B i‖ = 1)
    (hne : ¬RegularChamber B (capParameter n r)) :
    regularPrice n (capParameter n r) < price (basisForm B) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  obtain ⟨hl,hu⟩ := ChartGaussian.parameter_bounds B (by omega) hb hs
  have p := ExteriorHigh.Weights.Arithmetic.Reciprocal.of_large (d := d)
    (by omega) hk (hl.trans_lt hu) (fun hs' ht =>
      ExteriorHigh.Weights.Arithmetic.Extended.Replay.table (by omega) hk (hl.trans_lt hu) hs'.le ht)
  exact p.strict hn he hs rfl hk hb hne

/-- The cutoff on `sin² r` increases from 0.62 to 0.70. All endpoints
are included, with no external comparison or numerical hypotheses. -/
theorem UnitCapCover.small_cap_strict (hc : UnitCapCover v r)
    (hd : finrank ℝ E = n) (hn : 41 ≤ n) (hr : r ∈ Set.Ioo 0 (π / 2))
    (hs : sin r ^ 2 ≤ ExteriorHigh.upper n) :
    regularPrice n (capParameter n r) < Fintype.card ι := by
  have hp : (41:ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n:ℝ) := by linarith
  have hu : ExteriorHigh.upper n ≤ 0.70 := by
    unfold ExteriorHigh.upper
    split_ifs <;> norm_num
  have hcos : 0.30 ≤ cos r ^ 2 := by linarith only [hs,hu,sin_sq_add_cos_sq r]
  have hk : 1 < capParameter n r := by
    unfold capParameter
    linarith only [hp,mul_le_mul_of_nonneg_left hcos hpos.le]
  have he : (exteriorCut n : ℝ)*n ≤ 1000*capParameter n r := by
    apply (ExteriorHigh.upper_iff hn).mp
    rw [capParameter,mul_div_cancel_left₀ _ hpos.ne']
    linarith only [hs,sin_sq_add_cos_sq r]
  have hi := has_site hc hd (by omega)
  by_contra! hfail
  obtain ⟨B,_,hb,hsig,hne,hbad⟩ := hc.local_witness hd hn hr hk hfail
  exact hbad.not_gt (ExteriorHigh.strict hn he hsig hk hb hne)

theorem FrameRange.frame (hd : FrameRange n (capParameter n r)) (hr : r ∈ Set.Ioo 0 (π/2)) :
    Nonempty (FrameTest n r) := by
  have hn₀ : 0 < n := by cases hd <;> omega
  have hs := sin_pos_of_pos_of_lt_pi hr.1 (by linarith [hr.2,Real.pi_pos])
  have hc : cos r ^ 2 < 1 := by linarith only [sq_pos_of_pos hs,sin_sq_add_cos_sq r]
  have hkn : capParameter n r < n := mul_lt_of_lt_one_right (by positivity : (0:ℝ) < n) hc
  cases hd with
  | finite50 hn ht hk hu =>
    exact SignedFiniteAssembly.finite50 hn ht hk hu (SignedRegularBoxes.prices hn ht hk hkn)
  | finite120 hn ht hk hu =>
    exact SignedFiniteAssembly.finite120 hn ht hk hu (SignedRegularBoxes.prices (by omega) ht hk hkn)
  | unbounded hn hk =>
    exact SignedLargeTransfer.frame hn hk hkn

/-- In the signed-frame ranges the comparison needs no local test data. -/
theorem UnitCapCover.frame_strict (hc : UnitCapCover v r) (hd : finrank ℝ E = n)
    (hr : r ∈ Set.Ioo 0 (π/2)) (h : FrameRange n (capParameter n r)) :
    regularPrice n (capParameter n r) < Fintype.card ι := by
  have hn : 6 < n := by cases h <;> omega
  have hk : 1 < capParameter n r := by cases h <;> linarith
  have hi := has_site hc hd (by omega)
  exact hc.strict_of_frame hd hn hr hk (h.frame hr)

/-- One checked chart suffices; no tests on adjacent intervals are required. -/
theorem UnitCapCover.chart_strict (hc : UnitCapCover v r)
    (hd : finrank ℝ E = n) (hn : 41 ≤ n) (hu : n ≤ 365) (hr : r ∈ Set.Ioo 0 (π / 2))
    (hk : 1 < capParameter n r) (tests : ChartAssembly.Inputs n r) :
    regularPrice n (capParameter n r) < Fintype.card ι := by
  have hi := has_site hc hd (by omega)
  by_contra! hfail
  obtain ⟨b,_,hb,hs,hnr,hbad⟩ := hc.local_witness hd hn hr hk hfail
  apply hbad.not_gt
  apply ChartGaussian.price_of_moment_test b (by omega) hr hk hb hs hnr
    (regularPrice_strictMonoOn (by omega))
  rcases tests.sound hb hs hk hbad with htest | htest
  · exact ChartGaussian.Direct.momentTest b (by omega) hk hb hs
      (htest.test (by omega) hk hb hs)
  · exact ChartGaussian.momentTest_of_finiteTest b hn hu hk hb hs
      (ChartGaussian.finiteTest_of_envelopeTest b hn hb hs htest)

/-- The geometric reduction of strict comparison to the remaining tests. -/
theorem UnitCapCover.strict_of_comparisons (hc : UnitCapCover v r)
    (hd : finrank ℝ E = n) (hn : 41 ≤ n) (hr : r ∈ Set.Ioo 0 (π / 2))
    (hk : 1 < capParameter n r)
    (hstrips : 400*capParameter n r ≤ 2401 → AngularLoss.Exterior.C16.Remaining n (capParameter n r))
    (hangular : ∀ d : AngularLoss.Band, d.Covers n (capParameter n r) → d ≠ .calibration →
      AngularLoss.AngularInputs n (capParameter n r) d)
    (hchart : ChartRange n (capParameter n r) → ChartPartition.Tests n r) :
    regularPrice n (capParameter n r) < Fintype.card ι := by
  have hn0 : 0 < n := by omega
  have hi := has_site hc hd hn0
  by_contra! hfail
  rcases hc.failure_ranges hd hn hr hk hfail with ⟨h, b, _, hb, hs, hnr, hbad⟩ | h
  · rcases h.split with he | ht | ha
    · apply hbad.not_gt
      rcases he with ⟨_,hlo⟩ | ⟨_,hhi⟩
      · exact ((hstrips hlo).inputs hn hk hlo).strict hn hk hlo hs rfl hb hnr
      · exact ExteriorHigh.strict hn hhi hs hk hb hnr
    · have hu : n ≤ 365 := by
        rcases ht with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
      exact hfail.not_gt (hc.chart_strict hd hn hu hr hk ((hchart ht).inputs ht))
    · obtain ⟨d, hd', hrow⟩ := ha
      exact hbad.not_gt ((hangular d hrow hd').strict hrow hs rfl hb hnr)
  · exact hfail.not_gt (hc.frame_strict hd hr h)

/-- The large-cap range, including both sharp endpoints, needs no
numerical inputs. The list of centers may contain repetitions. -/
theorem UnitCapCover.large_cap_bound (hc : UnitCapCover v r)
    (hd : finrank ℝ E = n) (hn : 3 ≤ n) (hr : r ∈ Set.Ioo 0 (π / 2))
    (hk : capParameter n r ≤ 1) :
    regularPrice n (capParameter n r) ≤ Fintype.card ι ∧
      (regularPrice n (capParameter n r) = Fintype.card ι ↔ Extremal n v r) := by
  have hi := has_site hc hd (by omega)
  obtain ⟨hsites,hcross⟩ := hc.site_count hd (by omega) hr
  obtain ⟨hb,he⟩ := hc.large_caps hd hn hr hk (regularPrice_strictMonoOn hn)
    (regularPrice_count (by omega)) (fun _ => hsites) hcross
  exact ⟨hb,he,fun h => (h.attains hn hd hr).2⟩

/-- The angular calibration and the unbounded frame overlap on [6,6.0025].
No chart or additional angular band is needed in their union. -/
theorem UnitCapCover.bound_of_calibration (hc : UnitCapCover v r)
    (hd : finrank ℝ E = n) (hn : 41 ≤ n) (hr : r ∈ Set.Ioo 0 (π / 2))
    (range : 400*capParameter n r ≤ 2401 ∨ 400 ≤ n)
    (hc16 : AngularLoss.Exterior.C16.Remaining n (capParameter n r)) :
    regularPrice n (capParameter n r) ≤ Fintype.card ι ∧
      (regularPrice n (capParameter n r) = Fintype.card ι ↔ Extremal n v r) := by
  rcases le_or_gt (capParameter n r) 1 with hk | hk
  · exact hc.large_cap_bound hd (by omega) hr hk
  have hs : regularPrice n (capParameter n r) < Fintype.card ι := by
    by_cases hlo : 400*capParameter n r ≤ 2401
    · have hi := has_site hc hd (by omega)
      by_contra! hfail
      obtain ⟨B,_,hb,hsig,hne,hbad⟩ := hc.local_witness hd hn hr hk hfail
      exact hbad.not_gt ((hc16.inputs hn hk hlo).strict hn hk hlo hsig rfl hb hne)
    · exact hc.frame_strict hd hr (.unbounded (range.resolve_left hlo) (by linarith))
  exact ⟨hs.le,fun he => (hs.ne he).elim,fun he => (he.attains (by omega) hd hr).2⟩

/-- Assembly of the bound and equality classification. The low-dimensional
bound for `K > 1` is the input from Aquila. -/
theorem UnitCapCover.of_comparisons (hc : UnitCapCover v r)
    (hd : finrank ℝ E = n) (hn : 3 ≤ n) (hr : r ∈ Set.Ioo 0 (π / 2))
    (hsmall : n ≤ 40 → 1 < capParameter n r → regularPrice n (capParameter n r) ≤ Fintype.card ι)
    (hstrips : 400*capParameter n r ≤ 2401 → AngularLoss.Exterior.C16.Remaining n (capParameter n r))
    (hangular : ∀ d : AngularLoss.Band, d.Covers n (capParameter n r) → d ≠ .calibration →
      AngularLoss.AngularInputs n (capParameter n r) d)
    (hchart : ChartRange n (capParameter n r) → ChartPartition.Tests n r) :
    regularPrice n (capParameter n r) ≤ Fintype.card ι ∧
      (41 ≤ n → (regularPrice n (capParameter n r) = Fintype.card ι ↔ Extremal n v r)) := by
  rcases le_or_gt (capParameter n r) 1 with hk | hk
  · obtain ⟨hb,he⟩ := hc.large_cap_bound hd hn hr hk
    exact ⟨hb,fun _ => he⟩
  by_cases h : 41 ≤ n
  · have hs := hc.strict_of_comparisons hd h hr hk hstrips hangular hchart
    exact ⟨hs.le, fun _ => ⟨fun he => (hs.ne he).elim, fun he => (he.attains hn hd hr).2⟩⟩
  · exact ⟨hsmall (by omega) hk, fun hf => (h hf).elim⟩

end SphericalCovering
