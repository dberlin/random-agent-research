module

public import TiltIntervalDefs

@[expose] public section
namespace GaussianOrthoplex
open MeasureTheory Set Filter
open scoped Topology

theorem hasDerivAt_intervalWeight (t l x : ℝ) :
    HasDerivAt (fun u => intervalWeight t u x) ((x - t) * intervalWeight t l x) l := by
  unfold intervalWeight
  exact (((hasDerivAt_id' l).mul_const (x - t)).exp.const_mul (tiltWeight 0 x)).congr_deriv
    (by ring)

/-- Differentiation in the tilt, with domination on a compact parameter rectangle. -/
theorem hasDerivAt_intervalMoment {b t : ℝ} (hb : b ≤ t) (l : ℝ)
    {f : ℝ → ℝ} (hf : Continuous f) :
    HasDerivAt (fun u => ∫ x in b..t, f x * intervalWeight t u x)
      (∫ x in b..t, f x * ((x - t) * intervalWeight t l x)) l := by
  let F (u x : ℝ) := f x * intervalWeight t u x
  let G (u x : ℝ) := f x * ((x - t) * intervalWeight t u x)
  have hc (u : ℝ) : Continuous (F u) := hf.fun_mul (continuous_intervalWeight t u)
  have hg : Continuous (fun p : ℝ × ℝ => G p.1 p.2) := by
    unfold G intervalWeight tiltWeight
    fun_prop
  have hg' : Continuous (G l) := by unfold G intervalWeight tiltWeight; fun_prop
  have hd (x u : ℝ) : HasDerivAt (fun v => F v x) (G u x) u :=
    (hasDerivAt_intervalWeight t u x).const_mul (f x)
  let s := Icc (l - 1) (l + 1)
  have hs : s ∈ 𝓝 l := Icc_mem_nhds (by linarith) (by linarith)
  have hcompact : IsCompact (s ×ˢ Icc b t) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn (f := fun p => G p.1 p.2) hg.continuousOn
  have bound : ∀ᵐ x ∂volume.restrict (Ioc b t), ∀ u ∈ s, ‖G u x‖ ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact fun u hu => hC (u, x) ⟨hu, hx.1.le, hx.2⟩
  have hi : IntegrableOn (fun _ : ℝ => C) (Ioc b t) volume := continuous_const.integrableOn_Ioc
  have hm := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (bound := fun _ => C) (μ := volume.restrict (Ioc b t)) hs
    (Eventually.of_forall (fun u => (hc u).aestronglyMeasurable)) (hc l).integrableOn_Ioc
    hg'.aestronglyMeasurable bound hi (Eventually.of_forall (fun x u _ => hd x u))
  simp_rw [intervalIntegral.integral_of_le hb]
  exact hm.2

theorem hasDerivAt_intervalA_tilt {b t : ℝ} (hb : b ≤ t) (l : ℝ) :
    HasDerivAt (intervalA t b)
      ((∫ x in b..t, (x - t) * intervalWeight t l x) / tiltIntegral t 0 (fun _ => 1)) l := by
  have hd := hasDerivAt_intervalMoment hb l (show Continuous (fun _ : ℝ => (1 : ℝ)) from continuous_const)
  simp only [one_mul] at hd
  exact hd.div_const _

end GaussianOrthoplex
