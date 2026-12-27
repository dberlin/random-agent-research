module

public import Thm5_Upper

/-!
# Theorem 5, matching descriptions: the tilted table

`μ` is the law of independent signs of means `z_u = tanh v_u`; its density
against the fair table is `∏_u (1 + z_u g_u) = exp(v·g - Ψ(v))`.
* `tilt_mean_ge`: `E_μ ∏_i L_i ≥ ∏_i m_i(z)` (parity reduction);
* `tilt_moment_final`: `E_ν [exp(r R) |X|^r] ≤ 2^(k+1) exp(s d + w² d)`,
  `r = 1 + s`, `w = s + r/θ` (tangent estimate and the radial Taylor bound).
-/

@[expose] public section

namespace SelectiveLookup

open Real Finset
open scoped Classical BigOperators

noncomputable section

variable {I A : Type*} [Fintype I] [Fintype A]

omit [Fintype I] in
/-- Expectation of a product over coordinates of the uniform table. -/
theorem expect_prod_coord (F : A → Bool → ℝ) :
    (Finset.expect univ fun g : A → Bool => ∏ a, F a (g a)) =
      ∏ a, (F a true + F a false) / 2 := by
  rw [← tableMean_eq_expect, tableMean, ← Fintype.prod_sum F]
  simp only [Fintype.sum_bool, prod_div_distrib, prod_const, card_univ]

theorem prod_comp_eq_prod_pow (f : A → ℝ) (x : I → A) :
    ∏ i, f (x i) = ∏ a, f a ^ (univ.filter fun i => x i = a).card := by
  rw [← Finset.prod_fiberwise' univ x f]
  exact prod_congr rfl fun a _ => by rw [prod_const]

theorem tilt_monomial_ge (z : A → ℝ) (hz : ∀ a, 0 ≤ z a ∧ z a ≤ 1) (x : I → A) :
    ∏ i, z (x i) ≤ Finset.expect univ fun g : A → Bool =>
      (∏ a, (1 + z a * tableSign (g a))) * ∏ i, tableSign (g (x i)) := by
  have e1 : ∀ g : A → Bool, (∏ a, (1 + z a * tableSign (g a))) * ∏ i, tableSign (g (x i)) =
      ∏ a, (1 + z a * tableSign (g a)) *
        tableSign (g a) ^ (univ.filter fun i => x i = a).card := by
    intro g
    rw [prod_comp_eq_prod_pow (fun a => tableSign (g a)) x, prod_mul_distrib]
  simp only [e1]
  rw [expect_prod_coord
    (fun a b => (1 + z a * tableSign b) * tableSign b ^ (univ.filter fun i => x i = a).card),
    prod_comp_eq_prod_pow z x]
  refine prod_le_prod₀ (fun a _ => pow_nonneg (hz a).1 _) fun a _ => ?_
  have ht : tableSign true = -1 := by simp [tableSign]
  have hf : tableSign false = 1 := by simp [tableSign]
  rw [ht, hf, one_pow]
  rcases Nat.even_or_odd (univ.filter fun i => x i = a).card with h | h
  · rw [h.neg_one_pow]
    have := pow_le_one₀ (n := (univ.filter fun i => x i = a).card) (hz a).1 (hz a).2
    linarith
  · rw [h.neg_one_pow]
    have := pow_le_of_le_one (hz a).1 (hz a).2 h.pos.ne'
    linarith

/-- `E_μ ∏_i L_i ≥ ∏_i m_i(z)`: repeated signs replace powers of `z_u` by
their parity reductions, never smaller. -/
theorem tilt_mean_ge (p : I → A → ℝ) (hp : ∀ i a, 0 ≤ p i a) (z : A → ℝ)
    (hz : ∀ a, 0 ≤ z a ∧ z a ≤ 1) :
    ∏ i, ∑ a, p i a * z a ≤ Finset.expect univ fun g : A → Bool =>
      (∏ a, (1 + z a * tableSign (g a))) * ∏ i, rowForm (p i) g := by
  have e : ∀ g : A → Bool, ∏ i, rowForm (p i) g =
      ∑ x : I → A, drawMass p x * ∏ i, tableSign (g (x i)) := by
    intro g
    rw [← pathValue_one]
    unfold pathValue drawMass
    simp only [mul_one]
  simp only [e, mul_sum]
  rw [expect_sum_comm, Fintype.prod_sum (fun i a => p i a * z a)]
  refine sum_le_sum fun x _ => ?_
  have h := tilt_monomial_ge z hz x
  rw [prod_mul_distrib]
  calc (∏ i, p i (x i)) * ∏ i, z (x i)
      ≤ (∏ i, p i (x i)) * Finset.expect univ fun g : A → Bool =>
          (∏ a, (1 + z a * tableSign (g a))) * ∏ i, tableSign (g (x i)) :=
        mul_le_mul_of_nonneg_left h (prod_nonneg fun i _ => hp i _)
    _ = _ := by
        rw [mul_expect]
        exact expect_congr rfl fun g _ => by unfold drawMass; ring

omit [Fintype I] in
theorem tilt_weight_eq (v : A → ℝ) (g : A → Bool) :
    ∏ a, (1 + tanh (v a) * tableSign (g a)) =
      exp (rowForm v g - ∑ a, log (cosh (v a))) := by
  rw [rowForm, ← sum_sub_distrib, exp_sum]
  refine prod_congr rfl fun a _ => ?_
  rw [exp_sub, exp_log (cosh_pos _)]
  have hc := cosh_pos (v a)
  rcases Bool.eq_false_or_eq_true (g a) with h | h <;> rw [h]
  · have ht : tableSign true = -1 := by simp [tableSign]
    rw [ht, tanh_eq_sinh_div_cosh, mul_neg_one, mul_neg_one, ← cosh_sub_sinh]
    field_simp
    ring
  · have hf : tableSign false = 1 := by simp [tableSign]
    rw [hf, tanh_eq_sinh_div_cosh, mul_one, mul_one, ← cosh_add_sinh]
    field_simp

/-- Resolve the absolute values by row signs, with a linear term (the
likelihood) carried along. The linear term is treated as one more row. -/
theorem expect_exp_tilt_abs_le (c : A → ℝ) (hc : ∀ a, 0 ≤ c a) (w : I → A → ℝ)
    (hw : ∀ i a, 0 ≤ w i a) :
    (Finset.expect univ fun g : A → Bool => exp (rowForm c g + ∑ i, |rowForm (w i) g|)) ≤
      2 ^ (Fintype.card I + 1) * ∏ a, cosh (c a + ∑ i, w i a) := by
  have h := expect_exp_sum_abs_rowForm_le (I := Option I) (fun j => j.elim c w)
    (by rintro (_ | i) a <;> simp [hc, hw])
  simp only [Fintype.sum_option, Option.elim, Fintype.card_option] at h
  refine le_trans (expect_le_expect fun g _ => exp_le_exp.mpr ?_) h
  linarith [le_abs_self (rowForm c g)]

theorem tangent_rpow_le {y r : ℝ} (hy : 0 ≤ y) (hr : 0 ≤ r) : y ^ r ≤ exp (r * (y - 1)) := by
  have h : y ≤ exp (y - 1) := by simpa using add_one_le_exp (y - 1)
  calc y ^ r ≤ exp (y - 1) ^ r := rpow_le_rpow hy h hr
    _ = exp (r * (y - 1)) := by rw [← exp_mul, mul_comm]

/-- The exponential tangent estimate including the likelihood. -/
theorem tilt_moment_le {p : I → A → ℝ} (hp : ∀ i a, 0 ≤ p i a) {d : ℝ} {m : I → ℝ}
    {v : A → ℝ} {θ : ℝ} (hst : Stationary p d m v θ) {r : ℝ} (hr : 0 < r) :
    (Finset.expect univ fun g : A → Bool =>
      exp (r * (rowForm v g - ∑ a, log (cosh (v a)))) * |∏ i, rowForm (p i) g / m i| ^ r) ≤
      2 ^ (Fintype.card I + 1) * exp (-(r * ∑ a, log (cosh (v a))) - r * Fintype.card I +
        ∑ a, log (cosh ((r + r / θ) * v a))) := by
  let w : I → A → ℝ := fun i a => r * p i a / m i
  have hw : ∀ i a, 0 ≤ w i a := fun i a =>
    div_nonneg (mul_nonneg hr.le (hp i a)) (hst.mpos i).le
  have scale : ∀ i (g : A → Bool), |rowForm (w i) g| = r * (|rowForm (p i) g| / m i) := by
    intro i g
    have : rowForm (w i) g = r * (rowForm (p i) g / m i) := by
      simp only [rowForm, w, mul_sum, sum_div]
      exact sum_congr rfl fun a _ => by ring
    rw [this, abs_mul, abs_div, abs_of_pos hr, abs_of_pos (hst.mpos i)]
  have hv' : ∀ a, r * v a + ∑ i, w i a = (r + r / θ) * v a := by
    intro a
    have h1 : ∑ i, w i a = r * ∑ i, p i a / m i := by
      simp only [w, mul_sum]
      exact sum_congr rfl fun i _ => by ring
    have h2 : ∑ i, p i a / m i = v a / θ := by
      rw [hst.hv a, mul_div_cancel_left₀ _ hst.θpos.ne']
    rw [h1, h2]
    ring
  have key := expect_exp_tilt_abs_le (fun a => r * v a)
    (fun a => mul_nonneg hr.le (hst.v_nonneg hp a)) w hw
  have hpt : ∀ g : A → Bool,
      exp (r * (rowForm v g - ∑ a, log (cosh (v a)))) * |∏ i, rowForm (p i) g / m i| ^ r ≤
      exp (-(r * ∑ a, log (cosh (v a))) - r * Fintype.card I) *
        exp (rowForm (fun a => r * v a) g + ∑ i, |rowForm (w i) g|) := by
    intro g
    have h1 : |∏ i, rowForm (p i) g / m i| ≤ exp (∑ i, (|rowForm (p i) g| / m i - 1)) := by
      rw [abs_prod, exp_sum]
      refine prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => ?_
      rw [abs_div, abs_of_pos (hst.mpos i)]
      simpa using add_one_le_exp (|rowForm (p i) g| / m i - 1)
    have h2 : |∏ i, rowForm (p i) g / m i| ^ r ≤
        exp (r * ∑ i, (|rowForm (p i) g| / m i - 1)) := by
      calc _ ≤ exp (∑ i, (|rowForm (p i) g| / m i - 1)) ^ r :=
            rpow_le_rpow (abs_nonneg _) h1 hr.le
        _ = _ := by rw [← exp_mul, mul_comm]
    have h3 : r * rowForm v g = rowForm (fun a => r * v a) g := by
      simp only [rowForm, mul_sum, mul_assoc]
    have h4 : r * ∑ i, (|rowForm (p i) g| / m i - 1) =
        (∑ i, |rowForm (w i) g|) - r * Fintype.card I := by
      simp only [scale, ← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
      ring
    calc _ ≤ exp (r * (rowForm v g - ∑ a, log (cosh (v a)))) *
          exp (r * ∑ i, (|rowForm (p i) g| / m i - 1)) :=
          mul_le_mul_of_nonneg_left h2 (exp_pos _).le
      _ = _ := by
          rw [← exp_add, ← exp_add, h4, mul_sub, h3]
          congr 1
          ring
  calc _ ≤ Finset.expect univ fun g : A → Bool =>
        exp (-(r * ∑ a, log (cosh (v a))) - r * Fintype.card I) *
          exp (rowForm (fun a => r * v a) g + ∑ i, |rowForm (w i) g|) :=
        expect_le_expect fun g _ => hpt g
    _ = exp (-(r * ∑ a, log (cosh (v a))) - r * Fintype.card I) *
          Finset.expect univ fun g : A → Bool =>
            exp (rowForm (fun a => r * v a) g + ∑ i, |rowForm (w i) g|) := by
        rw [mul_expect]
    _ ≤ exp (-(r * ∑ a, log (cosh (v a))) - r * Fintype.card I) *
          (2 ^ (Fintype.card I + 1) * ∏ a, cosh (r * v a + ∑ i, w i a)) :=
        mul_le_mul_of_nonneg_left key (exp_pos _).le
    _ = _ := by
        simp only [hv']
        rw [exp_add, exp_sum]
        simp only [exp_log (cosh_pos _)]
        ring

private theorem tanh_deriv' (x : ℝ) : HasDerivAt tanh (1 / cosh x ^ 2) x := by
  rw [show tanh = fun y => sinh y / cosh y from funext tanh_eq_sinh_div_cosh]
  simpa only [← sq, cosh_sq_sub_sinh_sq] using
    (hasDerivAt_sinh x).fun_div (hasDerivAt_cosh x) (cosh_pos x).ne'

private theorem logCosh_deriv' (x : ℝ) :
    HasDerivAt (fun y => log (cosh y)) (tanh x) x := by
  rw [tanh_eq_sinh_div_cosh]
  exact (hasDerivAt_cosh x).log (cosh_pos x).ne'

private theorem compare_from_zero {f g f' g' : ℝ → ℝ} {w : ℝ} (hw : 0 ≤ w)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hg : ∀ x, HasDerivAt g (g' x) x)
    (h0 : f 0 = g 0) (h : ∀ x, 0 ≤ x → x ≤ w → f' x ≤ g' x) : f w ≤ g w := by
  have hd (x : ℝ) := (hg x).sub (hf x)
  have hm : MonotoneOn (g - f) (Set.Icc 0 w) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 w) (f' := g' - f')
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).hasDerivWithinAt) ?_
    intro x hx
    obtain ⟨hx0, hxw⟩ := interior_subset hx
    exact sub_nonneg.mpr (h x hx0 hxw)
  simpa [h0] using hm (Set.left_mem_Icc.mpr hw) (Set.right_mem_Icc.mpr hw) hw

/-- Second-order bound along the ray beyond the tilt: the second derivative
is decreasing and at most twice the entropy cost. -/
theorem logCosh_radial_le {x w : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ w) :
    log (cosh ((1 + w) * x)) ≤
      log (cosh x) + w * (x * tanh x) + w ^ 2 * (x * tanh x - log (cosh x)) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = x * tanh x - log (cosh x) := ⟨_, rfl⟩
  have hcurv : x ^ 2 / (2 * cosh x ^ 2) ≤ c := hc ▸ tiltCost_curvature_le hx
  rw [← hc]
  have inner : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (1 + t) * x) x t := fun t => by
    simpa using ((hasDerivAt_id' t).const_add 1).mul_const x
  have step1 : ∀ t : ℝ, 0 ≤ t → x * tanh ((1 + t) * x) ≤ x * tanh x + 2 * c * t := by
    intro t ht
    refine compare_from_zero (f := fun t => x * tanh ((1 + t) * x))
      (g := fun t => x * tanh x + 2 * c * t)
      (f' := fun t => x * (1 / cosh ((1 + t) * x) ^ 2 * x)) (g' := fun _ => 2 * c) ht
      (fun u => ((tanh_deriv' _).comp u (inner u)).const_mul x)
      (fun u => by simpa using ((hasDerivAt_id' u).const_mul (2 * c)).const_add (x * tanh x))
      (by simp) ?_
    intro u hu _
    have h1 : cosh x ≤ cosh ((1 + u) * x) := by
      rw [cosh_le_cosh, abs_of_nonneg hx, abs_of_nonneg (by positivity)]
      nlinarith
    have h2 : x ^ 2 / cosh ((1 + u) * x) ^ 2 ≤ x ^ 2 / cosh x ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg x) (pow_pos (cosh_pos x) 2)
        (pow_le_pow_left₀ (cosh_pos x).le h1 2)
    have h3 : x ^ 2 / cosh x ^ 2 = 2 * (x ^ 2 / (2 * cosh x ^ 2)) := by
      field_simp
    have h4 : x * (1 / cosh ((1 + u) * x) ^ 2 * x) = x ^ 2 / cosh ((1 + u) * x) ^ 2 := by
      ring
    rw [h4]
    linarith
  refine compare_from_zero (f := fun t => log (cosh ((1 + t) * x)))
    (g := fun t => log (cosh x) + t * (x * tanh x) + t ^ 2 * c)
    (f' := fun t => x * tanh ((1 + t) * x)) (g' := fun t => x * tanh x + 2 * c * t) hw
    (fun u => by
      have := (logCosh_deriv' ((1 + u) * x)).comp u (inner u)
      rw [mul_comm] at this
      exact this)
    (fun u => by
      have h1 := ((hasDerivAt_id' u).mul_const (x * tanh x)).const_add (log (cosh x))
      have h2 := ((hasDerivAt_id' u).pow 2).mul_const c
      have h3 := h1.add h2
      convert h3 using 1
      simp
      ring)
    (by simp) fun u hu _ => step1 u hu

theorem Psi_radial_le {p : I → A → ℝ} (hp : ∀ i a, 0 ≤ p i a) {d : ℝ} {m : I → ℝ}
    {v : A → ℝ} {θ : ℝ} (hst : Stationary p d m v θ) {w : ℝ} (hw : 0 ≤ w) :
    ∑ a, log (cosh ((1 + w) * v a)) ≤
      (∑ a, log (cosh (v a))) + w * (θ * Fintype.card I) + w ^ 2 * d := by
  refine (sum_le_sum fun a _ => logCosh_radial_le (hst.v_nonneg hp a) hw).trans (le_of_eq ?_)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    tilt_pairing p m hst.mpos v θ hst.hv hst.hrow, hst.hD]

/-- `E_ν [exp(r R) |X|^r] ≤ 2^(k+1) exp(s d + w² d)` with `r = 1 + s`,
`w = s + r/θ`. -/
theorem tilt_moment_final {p : I → A → ℝ} (hp : ∀ i a, 0 ≤ p i a) {d : ℝ} {m : I → ℝ}
    {v : A → ℝ} {θ : ℝ} (hst : Stationary p d m v θ) {s : ℝ} (hs : 0 ≤ s) :
    (Finset.expect univ fun g : A → Bool =>
      exp ((1 + s) * (rowForm v g - ∑ a, log (cosh (v a)))) *
        |∏ i, rowForm (p i) g / m i| ^ (1 + s)) ≤
      2 ^ (Fintype.card I + 1) * exp (s * d + (s + (1 + s) / θ) ^ 2 * d) := by
  have hr : 0 < 1 + s := by linarith
  have hw : 0 ≤ s + (1 + s) / θ := add_nonneg hs (div_nonneg hr.le hst.θpos.le)
  refine (tilt_moment_le hp hst hr).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity))
  obtain ⟨hΨ, -, -⟩ := stationary_budget p hp m hst.mpos v hst.θpos hst.hv hst.hrow hst.hD
  have h1 := Psi_radial_le hp hst hw
  have e : (1 + s + (1 + s) / θ) = 1 + (s + (1 + s) / θ) := by ring
  rw [e]
  have h2 : (s + (1 + s) / θ) * (θ * Fintype.card I) =
      s * (θ * Fintype.card I) + (1 + s) * Fintype.card I := by
    field_simp [hst.θpos.ne']
  rw [hΨ] at h1 ⊢
  nlinarith [h1, h2]

end

end SelectiveLookup
