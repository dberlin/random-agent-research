module

public import FEI

/-! Theorem 2, Steps 2–3: the exact envelope and its logarithmic reparametrization. -/

@[expose] public section
namespace FEI
open Finset Real
noncomputable section

variable {c M h : ℝ}

private def radius (c M x : ℝ) : ℝ := √(x ^ 2 + 4 * c * M)

private theorem radius_pos (hc : 0 < c) (hm : 0 < M) (x : ℝ) : 0 < radius c M x := by
  unfold radius
  positivity

private theorem radius_sq (hc : 0 < c) (hm : 0 < M) (x : ℝ) :
    radius c M x ^ 2 = x ^ 2 + 4 * c * M :=
  Real.sq_sqrt (by positivity)

theorem envelope_pos (hc : 0 < c) (hm : 0 < M) (x : ℝ) : 0 < envelope c M x := by
  have hlt : |x| < √(x ^ 2 + 4 * c * M) := by
    rw [← Real.sqrt_sq_eq_abs, Real.sqrt_lt_sqrt_iff (sq_nonneg x)]
    exact lt_add_of_pos_right _ (by positivity)
  unfold envelope
  linarith [neg_le_abs x]

theorem envelope_quadratic (hc : 0 < c) (hm : 0 < M) (x : ℝ) :
    envelope c M x * (envelope c M x - x) = c * M := by
  change ((x + radius c M x) / 2) * ((x + radius c M x) / 2 - x) = c * M
  linarith only [radius_sq hc hm x]

/-- The pointwise estimate holds for every positive real size, not just integer sizes. -/
theorem envelope_pointwise (hc : 0 < c) (hm : 0 < M) {k : ℝ} (hk : 0 < k) (z : ℝ) :
    min (M / k) z ≤ envelope c M (z - c * k) := by
  rcases le_total z (envelope c M (z - c * k)) with hz | hz
  · exact (min_le_right _ _).trans hz
  apply (min_le_left _ _).trans
  apply (div_le_iff₀ hk).2
  apply le_of_mul_le_mul_left _ hc
  linarith only [envelope_quadratic hc hm (z - c * k),
    mul_le_mul_of_nonneg_left hz (envelope_pos hc hm (z - c * k)).le]

private theorem radius_deriv (hc : 0 < c) (hm : 0 < M) (x : ℝ) :
    HasDerivAt (radius c M) (x / radius c M x) x := by
  have hd := ((hasDerivAt_pow 2 x).add_const (4 * c * M)).sqrt (by positivity)
  simpa [radius, mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using! hd

private theorem envelope_deriv (hc : 0 < c) (hm : 0 < M) (x : ℝ) :
    HasDerivAt (envelope c M) (envelope c M x / radius c M x) x := by
  have hr := radius_pos hc hm x
  have he : envelope c M x / radius c M x = (1 + x / radius c M x) / 2 := by
    change ((x + radius c M x) / 2) / radius c M x = _
    field_simp
    ring
  rw [he]
  exact ((hasDerivAt_id' x).add (radius_deriv hc hm x)).div_const 2

private theorem envelope_deriv_pos (hc : 0 < c) (hm : 0 < M) (x : ℝ) :
    0 < deriv (envelope c M) x := by
  rw [(envelope_deriv hc hm x).deriv]
  exact div_pos (envelope_pos hc hm x) (radius_pos hc hm x)

private theorem envelope_deriv₂ (hc : 0 < c) (hm : 0 < M) (x : ℝ) :
    HasDerivAt (deriv (envelope c M))
      (deriv (envelope c M) x * ((radius c M x - x) / radius c M x ^ 2)) x := by
  have hr := radius_pos hc hm x
  have hd : deriv (envelope c M) = fun y => envelope c M y / radius c M y :=
    funext fun y => (envelope_deriv hc hm y).deriv
  rw [hd]
  convert! (envelope_deriv hc hm x).fun_div (radius_deriv hc hm x) hr.ne' using 1
  field_simp

/-- The sharp global curvature bound is attained at `x = -2 * √(c * M / 3)`.
Writing `a = √(c * M / 3)` and `R = radius c M x`, the gap after clearing
positive denominators is `(R - 4*a)^2 + 2*(x + 2*a)^2`. -/
theorem envelope_curvature_max (hc : 0 < c) (hm : 0 < M) :
    IsGreatest (Set.range fun x => deriv (deriv (envelope c M)) x / deriv (envelope c M) x)
      (kappa / √(c * M)) := by
  let a := √(c * M / 3)
  have ha : 0 < a := by unfold a; positivity
  have ha2 : a ^ 2 = c * M / 3 := Real.sq_sqrt (by positivity)
  have hs : √(c * M) = √3 * a := by
    unfold a
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    ring
  have hscale : kappa / √(c * M) = 3 / (8 * a) := by
    rw [kappa, hs]
    field_simp
  have ratio (x : ℝ) : deriv (deriv (envelope c M)) x / deriv (envelope c M) x =
      (radius c M x - x) / radius c M x ^ 2 := by
    rw [(envelope_deriv₂ hc hm x).deriv, mul_div_cancel_left₀ _ (envelope_deriv_pos hc hm x).ne']
  rw [hscale]
  constructor
  · refine ⟨-2 * a, ?_⟩
    have hr : radius c M (-2 * a) = 4 * a := by
      unfold radius
      apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
      linarith only [ha2]
    simp only [ratio, hr]
    rw [div_eq_div_iff (by positivity) (by positivity)]
    ring
  · rintro _ ⟨x, rfl⟩
    simp only [ratio]
    rw [div_le_div_iff₀ (pow_pos (radius_pos hc hm x) 2) (by positivity)]
    linarith only [radius_sq hc hm x, ha2, sq_nonneg (radius c M x - 4 * a),
      sq_nonneg (x + 2 * a)]

private theorem log_arg_deriv (c h : ℝ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun u => log u / h - c) (v⁻¹ / h) v :=
  ((Real.hasDerivAt_log hv.ne').div_const h).sub_const c

private theorem envelope_log_deriv (hc : 0 < c) (hm : 0 < M) (h : ℝ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun u => envelope c M (log u / h - c))
      (deriv (envelope c M) (log v / h - c) / (h * v)) v := by
  have hd := (envelope_deriv hc hm (log v / h - c)).differentiableAt.hasDerivAt
  convert! hd.comp v (log_arg_deriv c h hv) using 1
  ring

private theorem envelope_log_deriv₂ (hc : 0 < c) (hm : 0 < M) (hh : 0 < h)
    {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun u => deriv (envelope c M) (log u / h - c) / (h * u))
      ((deriv (deriv (envelope c M)) (log v / h - c) -
        h * deriv (envelope c M) (log v / h - c)) / (h * v) ^ 2) v := by
  have hd := (envelope_deriv₂ hc hm (log v / h - c)).differentiableAt.hasDerivAt
  have hdv : HasDerivAt (fun u => h * u) h v := by
    simpa using (hasDerivAt_id' v).const_mul h
  convert! (hd.comp v (log_arg_deriv c h hv)).fun_div hdv (mul_pos hh hv).ne' using 1
  simp only [Function.comp_apply]
  field_simp

theorem envelope_log_strictMono (hc : 0 < c) (hm : 0 < M) (hh : 0 < h) :
    StrictMonoOn (fun v => envelope c M (log v / h - c)) (Set.Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · exact fun _ hv => (envelope_log_deriv hc hm h hv).continuousAt.continuousWithinAt
  intro v hv
  have hv' : 0 < v := interior_subset hv
  rw [(envelope_log_deriv hc hm h hv').deriv]
  exact div_pos (envelope_deriv_pos hc hm _) (mul_pos hh hv')

/-- Concavity on the whole positive axis, including equality at the sharp threshold. -/
theorem envelope_log_concave (hc : 0 < c) (hm : 0 < M) (hh : 0 < h)
    (hk : kappa ≤ h * √(c * M)) :
    ConcaveOn ℝ (Set.Ioi 0) (fun v => envelope c M (log v / h - c)) := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ioi _)
    (f' := fun v => deriv (envelope c M) (log v / h - c) / (h * v))
    (f'' := fun v => (deriv (deriv (envelope c M)) (log v / h - c) -
      h * deriv (envelope c M) (log v / h - c)) / (h * v) ^ 2)
    (fun _ hv => (envelope_log_deriv hc hm h hv).continuousAt.continuousWithinAt)
    (fun _ hv => (envelope_log_deriv hc hm h (interior_subset hv)).hasDerivWithinAt)
    (fun _ hv => (envelope_log_deriv₂ hc hm hh (interior_subset hv)).hasDerivWithinAt) ?_
  intro v _
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  apply sub_nonpos.mpr
  apply (div_le_iff₀ (envelope_deriv_pos hc hm _)).mp
  exact ((envelope_curvature_max hc hm).2 ⟨log v / h - c, rfl⟩).trans
    ((div_le_iff₀ (by positivity : 0 < √(c * M))).mpr hk)

/-- Jensen's inequality under a finite law with the size-biased exponential moment bound. -/
theorem envelope_mean {ι : Type*} [Fintype ι] {c M h : ℝ} (hc : 0 < c) (hm : 0 < M)
    (hh : 0 < h) (hk : kappa ≤ h * √(c * M)) (q k z : ι → ℝ) (hq : ∀ i, 0 ≤ q i)
    (hs : ∑ i, q i = 1) (hpos : ∀ i, 0 < k i)
    (hex : ∑ i, q i * Real.exp (h * (z i - c * (k i - 1))) ≤ 1) :
    ∑ i, q i * min (M / k i) (z i) ≤ envelope c M (-c) := by
  let v := fun i => Real.exp (h * (z i - c * (k i - 1)))
  let g := fun u => envelope c M (log u / h - c)
  have hv : ∀ i ∈ univ, v i ∈ Set.Ioi (0 : ℝ) := fun _ _ => Real.exp_pos _
  have hq' : ∀ i ∈ univ, 0 ≤ q i := fun i _ => hq i
  calc
    _ ≤ ∑ i, q i • g (v i) := by
      refine sum_le_sum fun i _ => ?_
      rw [smul_eq_mul]
      apply mul_le_mul_of_nonneg_left _ (hq i)
      unfold g v
      rw [Real.log_exp, mul_div_cancel_left₀ _ hh.ne',
        show z i - c * (k i - 1) - c = z i - c * k i by ring]
      exact envelope_pointwise hc hm (hpos i) _
    _ ≤ g (∑ i, q i • v i) := (envelope_log_concave hc hm hh hk).le_map_sum hq' hs hv
    _ ≤ g 1 := (envelope_log_strictMono hc hm hh).monotoneOn
      ((convex_Ioi (𝕜 := ℝ) (0 : ℝ)).sum_mem hq' hs hv) zero_lt_one hex
    _ = _ := by simp [g]

#print axioms envelope_pointwise
#print axioms envelope_curvature_max
#print axioms envelope_log_strictMono
#print axioms envelope_log_concave
#print axioms envelope_mean

end
end FEI
