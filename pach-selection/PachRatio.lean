module

public import Mathlib

@[expose] public section

namespace PachSelection

open Polynomial Complex Filter Topology

/-- Stability of the slice `A(v) + u B(v)` before setting `u = 0`. -/
def StableAffineSlice (A B : Polynomial ℝ) : Prop :=
  ∀ u v : ℂ, 0 < u.im → 0 < v.im → aeval v A + u * aeval v B ≠ 0

variable {A B : Polynomial ℝ}

private lemma slice_eval_real (P : Polynomial ℝ) (x : ℝ) :
    aeval (x : ℂ) P = ((P.eval x : ℝ) : ℂ) :=
  @aeval_algebraMap_apply_eq_algebraMap_eval ℝ ℂ _ _ _ x P

private lemma slice_analytic (P : Polynomial ℝ) :
    AnalyticOnNhd ℂ (fun z : ℂ => aeval z P) Set.univ :=
  fun z _ => Differentiable.analyticAt (fun w => (P.hasDerivAt_aeval w).differentiableAt) z

/-- The only possible root in the first variable cannot lie in the upper half-plane. -/
private lemma StableAffineSlice.root_im (hs : StableAffineSlice A B) {z : ℂ}
    (hz : 0 < z.im) : (-aeval z A / aeval z B).im ≤ 0 := by
  by_cases hB : aeval z B = 0
  · simp [hB]
  by_contra! h
  apply hs _ z h hz
  rw [div_mul_cancel₀ _ hB, add_neg_cancel]

/-- The specialization `u = 0` has no upper half-plane zeros if it is nonzero at 0.
At a putative zero, `-A/B` is holomorphic and takes a boundary value, so the open
mapping theorem would force it to vanish locally. -/
theorem StableAffineSlice.aeval_ne_zero (hs : StableAffineSlice A B)
    (hA : A.eval 0 ≠ 0) {z : ℂ} (hz : 0 < z.im) : aeval z A ≠ 0 := by
  intro ha
  have hb : aeval z B ≠ 0 := by
    intro h
    exact hs I z (by simp) hz (by simp [ha, h])
  let f : ℂ → ℂ := fun w => -aeval w A / aeval w B
  have hf : AnalyticAt ℂ f z := ((slice_analytic A z trivial).neg).div
    (slice_analytic B z trivial) hb
  have hz0 : f z = 0 := by simp [f, ha]
  rcases hf.eventually_constant_or_nhds_le_map_nhds with he | ho
  · have heq : (fun w : ℂ => aeval w A) =ᶠ[𝓝 z] (fun _ => (0 : ℂ)) := by
      filter_upwards [he, (slice_analytic B z trivial).continuousAt.eventually_ne hb] with w hw hn
      exact neg_eq_zero.mp ((div_eq_zero_iff.mp (hw.trans hz0)).resolve_right hn)
    have hall := (slice_analytic A).eq_of_eventuallyEq analyticOnNhd_const heq
    have := congrFun hall ((0 : ℝ) : ℂ)
    simp only [slice_eval_real, ofReal_eq_zero] at this
    exact hA this
  · rw [hz0] at ho
    have him : ∀ᶠ w in 𝓝 (0 : ℂ), w.im ≤ 0 := by
      apply ho
      change ∀ᶠ w in 𝓝 z, (f w).im ≤ 0
      filter_upwards [continuous_im.continuousAt.eventually (lt_mem_nhds hz)] with w hw
      exact hs.root_im hw
    have ht : Tendsto (fun t : ℝ => (t : ℂ) * I) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ => (t : ℂ) * I) := by fun_prop
      simpa using (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
    obtain ⟨t, ht₀, ht₁⟩ := ((eventually_mem_nhdsWithin).and (ht.eventually him)).exists
    exact (not_le_of_gt (show 0 < t from ht₀)) (by simpa using ht₁)

/-- No division hypothesis on `B`: when `B(z) = 0` the ratio is zero. -/
theorem StableAffineSlice.ratio_im_nonpos (hs : StableAffineSlice A B)
    {z : ℂ} (hz : 0 < z.im) : (aeval z B / aeval z A).im ≤ 0 := by
  by_contra! h
  have hn : aeval z B / aeval z A ≠ 0 := by
    intro he
    simp [he] at h
  have hp : 0 < (-(aeval z B / aeval z A)⁻¹).im := by
    rw [neg_im, inv_im, neg_div, neg_neg]
    exact div_pos h (normSq_pos.mpr hn)
  rw [inv_div, ← neg_div] at hp
  exact (hs.root_im hz).not_gt hp

/-- The vertical right derivative of the imaginary part is the real part of the
complex derivative. This only needs differentiability at the boundary point. -/
private lemma boundary_deriv_nonpos {f : ℂ → ℂ} {d : ℂ} {x : ℝ}
    (hd : HasDerivAt f d (x : ℂ)) (hx : (f x).im = 0)
    (him : ∀ z : ℂ, 0 < z.im → (f z).im ≤ 0) : d.re ≤ 0 := by
  have hline : HasDerivAt (fun z : ℂ => (x : ℂ) + z * I) I ((0 : ℝ) : ℂ) := by
    simpa using (((hasDerivAt_id' ((0 : ℝ) : ℂ)).mul_const I).const_add (x : ℂ))
  have hcomp : HasDerivAt (fun z : ℂ => f (x + z * I)) (d * I) ((0 : ℝ) : ℂ) :=
    HasDerivAt.comp _ (by simpa using hd : HasDerivAt f d ((x : ℂ) + ((0 : ℝ) : ℂ) * I)) hline
  have hdir : HasDerivAt (fun t : ℝ => (f (x + t * I)).im) d.re 0 := by
    simpa [mul_re, mul_im] using (hcomp.mul_const (-I)).real_of_complex
  apply le_of_tendsto hdir.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [zero_add, ofReal_zero, zero_mul, add_zero, hx, sub_zero, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt ht))
    (him _ (by simpa using (show 0 < t from ht)))

/-- The ratio clause of `GroupedSlices`, deduced from genuine bivariate stability. -/
theorem StableAffineSlice.ratio_antitoneOn (hs : StableAffineSlice A B)
    (hA : ∀ x : ℝ, 0 ≤ x → 0 < A.eval x) :
    AntitoneOn (fun x => B.eval x / A.eval x) (Set.Ici 0) := by
  let f : ℂ → ℂ := fun z => aeval z B / aeval z A
  have hreal (x : ℝ) : f x = ((B.eval x / A.eval x : ℝ) : ℂ) := by
    simp only [f, slice_eval_real, ofReal_div]
  have hd (x : ℝ) (hx : 0 ≤ x) : HasDerivAt f (deriv f x) (x : ℂ) := by
    have hn : aeval (x : ℂ) A ≠ 0 := by simp [slice_eval_real, (hA x hx).ne']
    exact ((B.hasDerivAt_aeval (x : ℂ)).div (A.hasDerivAt_aeval (x : ℂ)) hn).differentiableAt.hasDerivAt
  have hr (x : ℝ) (hx : 0 ≤ x) :
      HasDerivAt (fun t => B.eval t / A.eval t) (deriv f x).re x := by
    simpa only [hreal, ofReal_re] using (hd x hx).real_of_complex
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun x hx => (hr x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hr x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  rw [(hr x (interior_subset hx)).deriv]
  exact boundary_deriv_nonpos (hd x (interior_subset hx)) (by rw [hreal, ofReal_im])
    (fun _ hz => hs.ratio_im_nonpos hz)

/-- With the factorization already required by `GroupedSlices`, positivity of the
constant coefficient suffices for the ratio comparison. -/
theorem StableAffineSlice.grouped_ratio (hs : StableAffineSlice A B)
    (hfac : 0 < A.coeff 0 → ∃ n : ℕ, ∃ r : Fin n → ℝ, (∀ j, 0 ≤ r j) ∧
      ∀ v : ℝ, A.eval v = A.coeff 0 * ∏ j, (1 + r j * v)) :
    0 < A.coeff 0 → AntitoneOn (fun v => B.eval v / A.eval v) (Set.Ici 0) := by
  intro ha
  obtain ⟨n, r, hr, he⟩ := hfac ha
  apply hs.ratio_antitoneOn
  intro x hx
  rw [he]
  exact mul_pos ha (Finset.prod_pos fun j _ =>
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (hr j) hx))

end PachSelection
