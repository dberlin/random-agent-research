module
public import WindowIntegral
public import WindowLaw
public import WeightLimit
public import ParameterLimit
public import PathSampling

@[expose] public section
namespace CriticalOverlap
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped NNReal Topology Classical

/-- On each fixed log-time window away from the outer endpoints, the
conditioned increments converge against every bounded measurable test.
Both distinguished coordinates are retained in this comparison. -/
theorem interior_limit {a b σ : ℝ} (hab : a^2+b^2=1) (hσ : 0 < σ)
    (d : ℝ≥0) (hd : 0 < d) (f : Trace × Trace → ℝ) (hf : Measurable f)
    (hb : ∃ C, ∀ z, |f z| ≤ C) (s : ℕ → ℝ≥0) (hs : interior σ s) :
    Tendsto (fun n => observedMean a b σ n (s n) d f) atTop (𝓝 (blockMean a b d f)) := by
  let x := fun n => (logLength n ^ 2 / σ) / √(s n:ℝ)
  let v := fun n : ℕ => √(s n:ℝ) / √((n:ℝ) - ((s n:ℝ) + (s n:ℝ)*(d:ℝ)))
  let p := fun n : ℕ => normalBand ((logLength n ^ 2 / σ) / √(n:ℝ))
  let q := fun n => finiteWeight a b d (x n) (v n) (p n)
  obtain ⟨hx,hv,hp,he⟩ := survival_parameters hσ d s hs.1 hs.2.1 hs.2.2
  have hq : ∀ᶠ n in atTop, ((∀ᵐ z ∂windowBase d, 0 ≤ q n z) ∧
      Integrable (q n) (windowBase d) ∧ (∫ z, q n z ∂windowBase d) = 1) ∧
      observedMean a b σ n (s n) d f = ∫ z, q n z * f z.2 ∂windowBase d := by
    filter_upwards [he, (tendsto_nhdsWithin_iff.mp hx).2, eventually_gt_atTop 0]
      with n hn hx' hn'
    have heq : (WP.prod WP).real (survivor a b σ n) = p n :=
      path_mass (blend_motion hab) n hn' _
    have ht := observed_weight hab (hs.1 n) hn.2 hx' (heq.symm ▸ hn.1 :
      0 < (WP.prod WP).real (survivor a b σ n))
    dsimp only at ht
    rw [heq] at ht
    exact ⟨⟨finiteWeight_nn _ _ _ _ hx' hn.1,ht.1,ht.2.1⟩,ht.2.2 f hf hb⟩
  have hr := radial_density hab hd
  have ht := weight_limit (windowBase d) q (radialWeight a b d)
    (Eventually.of_forall (finiteWeight_tendsto a b d x v p hx hv hp))
    (hq.mono fun _ h => h.1) (radial_nn a b d) hr.1 hr.2 (fun z => f z.2)
    (hf.comp measurable_snd) (by obtain ⟨C,hC⟩ := hb; exact ⟨C,fun z => hC _⟩)
  exact ht.congr' (hq.mono fun _ h => h.2.symm)

end
end CriticalOverlap
