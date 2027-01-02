module

public import AngularMean

/-!
# Transport of bounded angular observables

The Hellinger estimate is applied before subtracting the common centering
constant. Only the argument change is measured under the regular law.
-/

@[expose] public section

namespace SphericalCovering.AngularLoss

open Finset MeasureTheory

noncomputable section

variable {n : ℕ} {D : Operator (Fin n)} {ρ τ : (Fin n → ℝ) → ℝ} {E E₀ K d q : ℝ}

theorem integral_cs {V A B : (Fin n → ℝ) → ℝ}
    (hi : Integrable V (orthant (Fin n))) (ha : Integrable A (orthant (Fin n)))
    (hb : Integrable B (orthant (Fin n)))
    (hp : ∀ᵐ x ∂orthant (Fin n), 0 ≤ A x ∧ 0 ≤ B x ∧ V x ^ 2 ≤ A x * B x) :
    (∫ x, V x ∂orthant (Fin n)) ^ 2 ≤
      (∫ x, A x ∂orthant (Fin n)) * ∫ x, B x ∂orthant (Fin n) := by
  let a := ∫ x, A x ∂orthant (Fin n)
  let b := ∫ x, B x ∂orthant (Fin n)
  let z := ∫ x, V x ∂orthant (Fin n)
  have h (t : ℝ) : 2*t*z ≤ t^2*a + b := by
    unfold z a b
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (ha.const_mul _) hb]
    apply integral_mono_ae (hi.const_mul _) ((ha.const_mul _).add hb)
    filter_upwards [hp] with x hx
    change 2*t*V x ≤ t^2*A x + B x
    rcases hx.1.eq_or_lt with he | hl
    · have hv := hx.2.2
      rw [← he, zero_mul] at hv
      rw [sq_eq_zero_iff.mp (le_antisymm hv (sq_nonneg _)), ← he, mul_zero, mul_zero, zero_add]
      exact hx.2.1
    apply le_of_mul_le_mul_left _ hl
    linarith only [sq_nonneg (t*A x - V x), hx.2.2]
  have ha₀ : 0 ≤ a := integral_nonneg_of_ae (hp.mono fun _ hx => hx.1)
  change z^2 ≤ a*b
  rcases ha₀.eq_or_lt with he | hl
  · rw [← he, zero_mul]
    by_cases hz : z = 0
    · simp [hz]
    have ht := h ((b+1)/z)
    rw [mul_assoc, div_mul_cancel₀ _ hz, ← he, mul_zero] at ht
    have hb₀ : 0 ≤ b := integral_nonneg_of_ae (hp.mono fun _ hx => hx.2.1)
    linarith only [ht, hb₀]
  have ht := h (z/a)
  field_simp at ht
  linarith only [ht]

private theorem bounded_integrable (h : Law ρ D E) {V : (Fin n → ℝ) → ℝ} {C : ℝ}
    (hm : Measurable V) (hb : ∀ᵐ x ∂orthant (Fin n), |V x| ≤ C) :
    Integrable (fun x => V x * ρ x) (orthant (Fin n)) := by
  refine (h.finite.const_mul C).mono' (hm.mul h.cont.measurable).aestronglyMeasurable ?_
  filter_upwards [hb] with x hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (h.pos x)]
  exact mul_le_mul_of_nonneg_right hx (h.pos x).le

private theorem bounded_mean (h : Law ρ D E) {V : (Fin n → ℝ) → ℝ} {C : ℝ}
    (hm : Measurable V) (hb : ∀ᵐ x ∂orthant (Fin n), |V x| ≤ C) :
    |∫ x, V x * ρ x ∂orthant (Fin n)| ≤ C := by
  have hi := bounded_integrable h hm hb
  refine abs_integral_le_integral_abs.trans ((integral_mono_ae hi.abs
    (h.finite.const_mul C) ?_).trans_eq ?_)
  · filter_upwards [hb] with x hx
    rw [abs_mul, abs_of_pos (h.pos x)]
    exact mul_le_mul_of_nonneg_right hx (h.pos x).le
  · rw [integral_const_mul, h.prob, mul_one]

private theorem hellinger_bound {K d q : ℝ} (hkd : 5 ≤ K*d)
    (hh : 2*K*d * hellingerSq ρ τ ≤ q^2) :
    hellingerSq ρ τ ≤ (32/100 * q)^2 := by
  have hp : 0 ≤ hellingerSq ρ τ := integral_nonneg fun _ => sq_nonneg _
  linarith only [hh, mul_le_mul_of_nonneg_right hkd hp, sq_nonneg q]

private theorem density_diff_sq {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (r-s)^2 ≤ (Real.sqrt r - Real.sqrt s)^2 * (2*(r+s)) := by
  have he : r-s = (Real.sqrt r - Real.sqrt s) * (Real.sqrt r + Real.sqrt s) := by
    rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt hr, Real.sq_sqrt hs]
  rw [he, mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  linarith only [Real.sq_sqrt hr, Real.sq_sqrt hs, sq_nonneg (Real.sqrt r - Real.sqrt s)]

/-- Scalar Hellinger transport with any common pointwise upper bound `Z`
on the square of the statistic, integrated separately against both laws. -/
theorem observable_hellinger (h : Law ρ D E) (h₀ : Law τ D E₀)
    {V Z : (Fin n → ℝ) → ℝ}
    (hi : Integrable (fun x => V x * ρ x) (orthant (Fin n)))
    (hi₀ : Integrable (fun x => V x * τ x) (orthant (Fin n)))
    (hz : Integrable (fun x => Z x * ρ x) (orthant (Fin n)))
    (hz₀ : Integrable (fun x => Z x * τ x) (orthant (Fin n)))
    (hb : ∀ᵐ x ∂orthant (Fin n), V x ^ 2 ≤ Z x) :
    ((∫ x, V x * ρ x ∂orthant (Fin n)) - (∫ x, V x * τ x ∂orthant (Fin n))) ^ 2 ≤
      hellingerSq ρ τ * (2*((∫ x, Z x * ρ x ∂orthant (Fin n)) +
        ∫ x, Z x * τ x ∂orthant (Fin n))) := by
  have hf : Integrable (fun x => (Real.sqrt (ρ x) - Real.sqrt (τ x))^2)
      (orthant (Fin n)) := by
    refine (h.finite.add h₀.finite).mono'
      ((h.cont.sqrt.sub h₀.cont.sqrt).pow 2).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Pi.add_apply]
    linarith only [Real.sq_sqrt (h.pos x).le, Real.sq_sqrt (h₀.pos x).le,
      mul_nonneg (Real.sqrt_nonneg (ρ x)) (Real.sqrt_nonneg (τ x))]
  rw [← integral_sub hi hi₀, ← integral_add hz hz₀, ← integral_const_mul]
  apply integral_cs (hi.sub hi₀) hf ((hz.add hz₀).const_mul _)
  filter_upwards [hb] with x hx
  have hr := (h.pos x).le
  have hs := (h₀.pos x).le
  have hp : 0 ≤ Z x := (sq_nonneg _).trans hx
  simp only [Pi.sub_apply, Pi.add_apply]
  refine ⟨sq_nonneg _, by positivity, ?_⟩
  rw [← mul_sub, mul_pow]
  exact (mul_le_mul hx (density_diff_sq hr hs) (sq_nonneg _) hp).trans_eq (by ring)

private theorem shifted_mean (h : Law ρ D E) {V : (Fin n → ℝ) → ℝ} {c : ℝ}
    (hm : Measurable V) (hb : ∀ᵐ x ∂orthant (Fin n), |V x + c| ≤ eps) :
    Integrable (fun x => V x * ρ x) (orthant (Fin n)) ∧
    (∫ x, (V x + c) * ρ x ∂orthant (Fin n)) =
      (∫ x, V x * ρ x ∂orthant (Fin n)) + c := by
  have hi := bounded_integrable h (hm.add measurable_const) hb
  have hv : Integrable (fun x => V x * ρ x) (orthant (Fin n)) := by
    refine (hi.sub (h.finite.const_mul c)).congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply, Pi.add_apply, add_mul, add_sub_cancel_right]
  refine ⟨hv, ?_⟩
  simp only [add_mul]
  rw [integral_add hv (h.finite.const_mul _), integral_const_mul, h.prob, mul_one]

private theorem bounded_change (h : Law ρ D E) (h₀ : Law τ D E₀)
    (hkd : 5 ≤ K*d) (hh : 2*K*d * hellingerSq ρ τ ≤ q^2)
    {V : (Fin n → ℝ) → ℝ} {c : ℝ}
    (hm : Measurable V) (hb : ∀ᵐ x ∂orthant (Fin n), |V x + c| ≤ eps) :
    ((∫ x, V x * ρ x ∂orthant (Fin n)) - (∫ x, V x * τ x ∂orthant (Fin n))) ^ 2 ≤
      (64/100 * eps * q)^2 := by
  have hb₂ : ∀ᵐ x ∂orthant (Fin n), (V x + c)^2 ≤ eps^2 :=
    hb.mono fun _ hx => sq_le_sq.mpr (hx.trans (le_abs_self _))
  have ht := observable_hellinger h h₀ (V := fun x => V x + c) (Z := fun _ => eps^2)
    (bounded_integrable h (hm.add measurable_const) hb)
    (bounded_integrable h₀ (hm.add measurable_const) hb)
    (h.finite.const_mul _) (h₀.finite.const_mul _) hb₂
  rw [(shifted_mean h hm hb).2, (shifted_mean h₀ hm hb).2, add_sub_add_right_eq_sub,
    integral_const_mul, integral_const_mul, h.prob, h₀.prob] at ht
  exact ht.trans ((mul_le_mul_of_nonneg_right (hellinger_bound hkd hh)
    (by positivity)).trans_eq (by ring))

private theorem diff_bound {V W : (Fin n → ℝ) → ℝ} {c : ℝ}
    (hb : ∀ᵐ x ∂orthant (Fin n), |V x + c| ≤ eps)
    (hb₀ : ∀ᵐ x ∂orthant (Fin n), |W x + c| ≤ eps) :
    ∀ᵐ x ∂orthant (Fin n), |(V x - W x)^2| ≤ (2*eps)^2 := by
  filter_upwards [hb, hb₀] with x hx hy
  rw [abs_of_nonneg (sq_nonneg _)]
  apply sq_le_sq.mpr
  refine le_trans ?_ (le_abs_self _)
  rw [abs_le] at hx hy ⊢
  constructor <;> linarith only [hx, hy]

private theorem mean_difference (h₀ : Law τ D E₀)
    {V W : (Fin n → ℝ) → ℝ} {c : ℝ} (hm : Measurable V) (hm₀ : Measurable W)
    (hb : ∀ᵐ x ∂orthant (Fin n), |V x + c| ≤ eps)
    (hb₀ : ∀ᵐ x ∂orthant (Fin n), |W x + c| ≤ eps)
    (hc : (∫ x, W x * τ x ∂orthant (Fin n)) = 0) :
    (∫ x, V x * τ x ∂orthant (Fin n)) ^ 2 ≤
      ∫ x, (V x - W x)^2 * τ x ∂orthant (Fin n) := by
  have hi := (shifted_mean h₀ hm hb).1
  have hi₀ := (shifted_mean h₀ hm₀ hb₀).1
  have hz := bounded_integrable h₀ ((hm.sub hm₀).pow_const 2) (diff_bound hb hb₀)
  have ht := integral_cs (hi.sub hi₀) hz h₀.finite (Filter.Eventually.of_forall fun x => by
    simp only [Pi.sub_apply]
    refine ⟨mul_nonneg (sq_nonneg _) (h₀.pos x).le, (h₀.pos x).le, ?_⟩
    exact le_of_eq (by ring))
  simp only [Pi.sub_apply] at ht
  rwa [integral_sub hi hi₀, hc, sub_zero, h₀.prob, mul_one] at ht

private theorem sum_add_bound {f g : Fin n → ℝ} {A B : ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hf : ∑ i, f i ^ 2 ≤ A^2) (hg : ∑ i, g i ^ 2 ≤ B^2) :
    ∑ i, (f i + g i)^2 ≤ (A+B)^2 := by
  have h := (sum_mul_sq_le_sq_mul_sq univ f g).trans (mul_le_mul hf hg
    (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  rw [← mul_pow] at h
  have ht := le_of_sq_le_sq h (mul_nonneg ha hb)
  simp only [add_sq, sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  linarith only [hf, hg, ht]

/-- Small-energy estimate for centered `j₀`. The uncentered observables
are bounded by `eps`, and adding a common `c` cancels in both differences. -/
theorem j_mean_small (h : Law ρ D E) (h₀ : Law τ D E₀)
    (hq : 0 ≤ q) (hkd : 5 ≤ K*d) (hh : 2*K*d * hellingerSq ρ τ ≤ q^2)
    {j j₀ : (Fin n → ℝ) → Fin n → ℝ} {c : ℝ}
    (hm : ∀ i, Measurable (fun x => j x i)) (hm₀ : ∀ i, Measurable (fun x => j₀ x i))
    (hb : ∀ i, ∀ᵐ x ∂orthant (Fin n), |j x i + c| ≤ eps)
    (hb₀ : ∀ i, ∀ᵐ x ∂orthant (Fin n), |j₀ x i + c| ≤ eps)
    (hc : ∀ i, (∫ x, j₀ x i * τ x ∂orthant (Fin n)) = 0)
    (harg : ∑ i, (∫ x, (j x i - j₀ x i)^2 * τ x ∂orthant (Fin n)) ≤ 4*eps^2*q^2) :
    ∑ i, (∫ x, j x i * ρ x ∂orthant (Fin n)) ^ 2 ≤
      ((64/100 * Real.sqrt n + 2) * eps * q)^2 := by
  let f := fun i => (∫ x, j x i * ρ x ∂orthant (Fin n)) - ∫ x, j x i * τ x ∂orthant (Fin n)
  let g := fun i => ∫ x, j x i * τ x ∂orthant (Fin n)
  have he : 0 ≤ eps := by norm_num [eps]
  have hf : ∑ i, f i ^ 2 ≤ (64/100 * Real.sqrt n * eps * q)^2 := by
    refine (sum_le_sum (s := univ) (fun i _ =>
      bounded_change h h₀ hkd hh (hm i) (hb i))).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    ring
  have hg : ∑ i, g i ^ 2 ≤ (2*eps*q)^2 := by
    refine (sum_le_sum (s := univ) (fun i _ =>
      mean_difference h₀ (hm i) (hm₀ i) (hb i) (hb₀ i) (hc i))).trans ?_
    exact harg.trans_eq (by ring)
  have ht := sum_add_bound (by positivity) (by positivity) hf hg
  simp only [f, g, sub_add_cancel] at ht
  exact ht.trans_eq (by ring)

/-- Far from the small-energy regime only the bound after centering is needed. -/
theorem j_mean_large (h : Law ρ D E)
    {j : (Fin n → ℝ) → Fin n → ℝ} (hm : ∀ i, Measurable (fun x => j x i))
    (hb : ∀ i, ∀ᵐ x ∂orthant (Fin n), |j x i| ≤ 2*eps) :
    ∑ i, (∫ x, j x i * ρ x ∂orthant (Fin n)) ^ 2 ≤
      (2 * Real.sqrt n * eps)^2 := by
  refine (sum_le_sum (s := univ) fun i _ =>
    sq_le_sq.mpr ((bounded_mean h (hm i) (hb i)).trans (le_abs_self _))).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  ring

variable {g g₀ : (Fin n → ℝ) → Fin n → ℝ}

private theorem dot_square (X : (Fin n → ℝ) → Fin n → ℝ)
    (hb : ∀ i, ∀ᵐ x ∂orthant (Fin n), |g x i| ≤ eps) :
    ∀ᵐ x ∂orthant (Fin n), (∑ i, g x i * X x i)^2 ≤
      (n * eps^2) * ∑ i, X x i ^ 2 := by
  filter_upwards [ae_all_iff.mpr hb] with x hx
  refine (sum_mul_sq_le_sq_mul_sq univ (g x) (X x)).trans
    (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _))
  refine (sum_le_sum (s := univ) fun i _ =>
    sq_le_sq.mpr ((hx i).trans (le_abs_self _))).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem dot_integrable (h : Law ρ D E) {X : (Fin n → ℝ) → Fin n → ℝ}
    (hx : ∀ i, Measurable (fun x => X x i))
    (hi : Integrable (fun x => (∑ i, X x i ^ 2) * ρ x) (orthant (Fin n)))
    (hm : ∀ i, Measurable (fun x => g x i))
    (hb : ∀ i, ∀ᵐ x ∂orthant (Fin n), |g x i| ≤ eps) :
    Integrable (fun x => (∑ i, g x i * X x i) * ρ x) (orthant (Fin n)) := by
  refine (h.finite.add (hi.const_mul (n * eps^2))).mono'
    ((Finset.measurable_fun_sum _ (fun i _ => (hm i).mul (hx i))).mul
      h.cont.measurable).aestronglyMeasurable ?_
  filter_upwards [dot_square X hb] with x hx'
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (h.pos x), Pi.add_apply, ← mul_assoc, ← one_add_mul]
  apply mul_le_mul_of_nonneg_right _ (h.pos x).le
  linarith only [hx', sq_nonneg (|∑ i, g x i * X x i| - 1/2), sq_abs (∑ i, g x i * X x i)]

private theorem deformation_dot_integrable (h : Law ρ D E)
    (hm : ∀ i, Measurable (fun x => g x i))
    (hb : ∀ i, ∀ᵐ x ∂orthant (Fin n), |g x i| ≤ eps) :
    Integrable (fun x => (∑ i, g x i * D x i) * ρ x) (orthant (Fin n)) :=
  dot_integrable h (X := D)
    (fun i => ((continuous_apply i).comp D.continuous_of_finiteDimensional).measurable)
    h.second hm hb

/-- The density change for `g` costs a factor `sqrt n`, but is quadratic in `q`. -/
theorem g_change_law (h : Law ρ D E) (h₀ : Law τ D E₀)
    (he : E ≤ q^2) (he₀ : E₀ ≤ 3*q^2) (hkd : 5 ≤ K*d)
    (hh : 2*K*d * hellingerSq ρ τ ≤ q^2)
    (hm : ∀ i, Measurable (fun x => g x i))
    (hb : ∀ i, ∀ᵐ x ∂orthant (Fin n), |g x i| ≤ eps) :
    |(∫ x, (∑ i, g x i * D x i) * ρ x ∂orthant (Fin n)) -
      (∫ x, (∑ i, g x i * D x i) * τ x ∂orthant (Fin n))| ≤
      32/100 * Real.sqrt (10*n) * eps * q^2 := by
  have hp : 0 ≤ eps := by norm_num [eps]
  let C := (n : ℝ) * eps^2
  have hc : 0 ≤ C := by unfold C; positivity
  have hi : Integrable (fun x => C * deformationSq D x * ρ x) (orthant (Fin n)) := by
    simp only [mul_assoc]; exact h.second.const_mul C
  have hi₀ : Integrable (fun x => C * deformationSq D x * τ x) (orthant (Fin n)) := by
    simp only [mul_assoc]; exact h₀.second.const_mul C
  have ht := observable_hellinger h h₀ (V := fun x => ∑ i, g x i * D x i)
    (Z := fun x => C * deformationSq D x) (deformation_dot_integrable h hm hb)
    (deformation_dot_integrable h₀ hm hb) hi hi₀ (dot_square D hb)
  simp only [mul_assoc C, integral_const_mul, h.value, h₀.value] at ht
  have he' : 2*(C*E + C*E₀) ≤ 10*C*q^2 := by
    linarith only [mul_le_mul_of_nonneg_left he hc, mul_le_mul_of_nonneg_left he₀ hc,
      mul_nonneg hc (sq_nonneg q)]
  apply abs_le_of_sq_le_sq _ (by positivity)
  refine ht.trans ((mul_le_mul (hellinger_bound hkd hh) he'
    (by have := h.nonneg; have := h₀.nonneg; positivity) (sq_nonneg _)).trans_eq ?_)
  unfold C
  simp only [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 10*(n : ℝ))]
  ring

/-- The change of arguments under the regular law uses Cauchy only once,
on the whole vector of differences. -/
theorem g_change_argument (h₀ : Law τ D E₀) (he₀ : E₀ ≤ 3*q^2)
    (hm : ∀ i, Measurable (fun x => g x i)) (hm₀ : ∀ i, Measurable (fun x => g₀ x i))
    (hb : ∀ i, ∀ᵐ x ∂orthant (Fin n), |g x i| ≤ eps)
    (hb₀ : ∀ i, ∀ᵐ x ∂orthant (Fin n), |g₀ x i| ≤ eps)
    (harg : ∑ i, (∫ x, (g x i - g₀ x i)^2 * τ x ∂orthant (Fin n)) ≤ 4*eps^2*q^2) :
    |(∫ x, (∑ i, g x i * D x i) * τ x ∂orthant (Fin n)) -
      (∫ x, (∑ i, g₀ x i * D x i) * τ x ∂orthant (Fin n))| ≤ 4 * eps * q^2 := by
  have hp : 0 ≤ eps := by norm_num [eps]
  have hi := deformation_dot_integrable h₀ hm hb
  have hi₀ := deformation_dot_integrable h₀ hm₀ hb₀
  have hz (i : Fin n) : Integrable
      (fun x => (g x i - g₀ x i)^2 * τ x) (orthant (Fin n)) := by
    refine bounded_integrable h₀ (C := (2*eps)^2) (((hm i).sub (hm₀ i)).pow_const 2) ?_
    exact diff_bound (c := 0) (by simpa only [add_zero] using hb i)
      (by simpa only [add_zero] using hb₀ i)
  have hs := integrable_finsetSum univ fun i _ => hz i
  have ht := integral_cs (hi.sub hi₀) hs h₀.second (Filter.Eventually.of_forall fun x => by
    have hx := (h₀.pos x).le
    refine ⟨sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) hx,
      mul_nonneg (deformationSq_nonneg D x) hx, ?_⟩
    simp only [Pi.sub_apply, ← Finset.sum_mul, ← sub_mul, mul_pow, deformationSq]
    have hcs := sum_mul_sq_le_sq_mul_sq univ (fun i => g x i - g₀ x i) (D x)
    simp only [sub_mul, sum_sub_distrib] at hcs
    refine (mul_le_mul_of_nonneg_right hcs (sq_nonneg (τ x))).trans_eq ?_
    ring)
  simp only [Pi.sub_apply] at ht
  rw [integral_sub hi hi₀, integral_finsetSum univ (fun i _ => hz i), h₀.value] at ht
  apply abs_le_of_sq_le_sq _ (by positivity)
  refine ht.trans ((mul_le_mul harg he₀ h₀.nonneg (by positivity)).trans ?_)
  linarith only [mul_nonneg (sq_nonneg eps) (sq_nonneg (q^2))]

theorem g_mean_small (h : Law ρ D E) (h₀ : Law τ D E₀)
    (he : E ≤ q^2) (he₀ : E₀ ≤ 3*q^2) (hkd : 5 ≤ K*d)
    (hh : 2*K*d * hellingerSq ρ τ ≤ q^2)
    (hm : ∀ i, Measurable (fun x => g x i)) (hm₀ : ∀ i, Measurable (fun x => g₀ x i))
    (hb : ∀ i, ∀ᵐ x ∂orthant (Fin n), |g x i| ≤ eps)
    (hb₀ : ∀ i, ∀ᵐ x ∂orthant (Fin n), |g₀ x i| ≤ eps)
    (harg : ∑ i, (∫ x, (g x i - g₀ x i)^2 * τ x ∂orthant (Fin n)) ≤ 4*eps^2*q^2) :
    |(∫ x, (∑ i, g x i * D x i) * ρ x ∂orthant (Fin n)) -
      (∫ x, (∑ i, g₀ x i * D x i) * τ x ∂orthant (Fin n))| ≤
      (32/100 * Real.sqrt (10*n) + 4) * eps * q^2 := by
  exact (abs_sub_le _ _ _).trans ((add_le_add (g_change_law h h₀ he he₀ hkd hh hm hb)
    (g_change_argument h₀ he₀ hm hm₀ hb hb₀ harg)).trans_eq (by ring))

/-- Extension of the radial first moment identity to signed observables:
subtract the two nonnegative statistics `|V| + V` and `|V|`. -/
theorem signed_radial_first_moment (hM : Signed (gram D d a) K)
    (hn : 0 < (n : ℝ)) (hK : 0 < K) {V : (Fin n → ℝ) → ℝ} (hm : Measurable V)
    (hr : ∀ (r : ℝ), 0 < r → ∀ x, V (r • x) = V x)
    (hi : Integrable (fun x => V x * density (gram D d a) K x) (orthant (Fin n))) :
    let ρ := density (gram D d a) K
    (∫ x, radialFactor D d a K x * (V x * ρ x) ∂orthant (Fin n)) =
      radialScale n * ∫ x, V x * ρ x ∂orthant (Fin n) := by
  let ρ := density (gram D d a) K
  have h := density_law hM (gram_continuous D d a) hK (by simpa using hn) D
  have hm' : Measurable (fun x => |V x|) := continuous_abs.measurable.comp hm
  have ha : Integrable (fun x => |V x| * ρ x) (orthant (Fin n)) := by
    refine hi.abs.congr (Filter.Eventually.of_forall fun x => ?_)
    change |V x * ρ x| = |V x| * ρ x
    rw [abs_mul, abs_of_pos (show 0 < ρ x from h.pos x)]
  have hb : Integrable (fun x => (|V x| + V x) * ρ x) (orthant (Fin n)) := by
    simp only [add_mul]
    exact ha.add hi
  obtain ⟨ia, ea⟩ := orthant_radial_first_moment hM hn hK (F := fun x => |V x|)
    hm' (fun _ => abs_nonneg _) (fun r hp x => congrArg abs (hr r hp x)) ha
  obtain ⟨ib, eb⟩ := orthant_radial_first_moment hM hn hK (F := fun x => |V x| + V x)
    (hm'.add hm) (fun x => by linarith only [neg_le_abs (V x)])
    (fun r hp x => by rw [hr r hp x]) hb
  have ht := congrArg₂ (· - ·) eb ea
  rw [← integral_sub ib ia, ← mul_sub, ← integral_sub hb ha] at ht
  simpa only [← mul_sub, ← sub_mul, add_sub_cancel_left] using ht

private theorem angular_dot_data (hM : Signed (gram D d a) K)
    (hn : 0 < (n : ℝ)) (hK : 0 < K)
    (hm : ∀ i, Measurable (fun x => g x i))
    (hb : ∀ i, ∀ᵐ x ∂orthant (Fin n), |g x i| ≤ eps) :
    let ρ := density (gram D d a) K
    let X := fun x => D (angularW D d a K x)
    Measurable (fun x => ∑ i, g x i * X x i) ∧
    Integrable (fun x => (∑ i, g x i * X x i) * ρ x) (orthant (Fin n)) ∧
    Integrable (fun x => (∑ i, X x i ^ 2) * ρ x) (orthant (Fin n)) := by
  let ρ := density (gram D d a) K
  let X := fun x => D (angularW D d a K x)
  have h := density_law hM (gram_continuous D d a) hK (by simpa using hn) D
  have hx (i) : Measurable (fun x => X x i) :=
    ((continuous_apply i).comp D.continuous_of_finiteDimensional).measurable.comp
      ((measurable_const.div (gramQuadratic_continuous D d a).sqrt.measurable).smul measurable_id)
  have hs : Integrable (fun x => (∑ i, X x i ^ 2) * ρ x) (orthant (Fin n)) :=
    (angularW_moment hM hn hK (deformationSq_continuous D) (deformationSq_nonneg D) (by
      intro r x
      simp only [deformationSq, map_smul, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum])).1
  exact ⟨Finset.measurable_fun_sum _ (fun i _ => (hm i).mul (hx i)),
    dot_integrable h hx hs hm hb, hs⟩

/-- The signed `g` term can be evaluated in Gaussian coordinates using the
same radial scale as the centroid. -/
theorem g_radial_mean (hM : Signed (gram D d a) K)
    (hn : 0 < (n : ℝ)) (hK : 0 < K)
    (hm : ∀ i, Measurable (fun x => g x i))
    (hb : ∀ i, ∀ᵐ x ∂orthant (Fin n), |g x i| ≤ eps)
    (hr : ∀ (r : ℝ), 0 < r → ∀ x, g (r • x) = g x) :
    let ρ := density (gram D d a) K
    (∫ x, (∑ i, g x i * D x i) * ρ x ∂orthant (Fin n)) =
      radialScale n * ∫ x, (∑ i, g x i * D (angularW D d a K x) i) * ρ x ∂orthant (Fin n) := by
  obtain ⟨hv, hi, _⟩ := angular_dot_data hM hn hK hm hb
  refine Eq.trans ?_ (signed_radial_first_moment hM hn hK hv (fun r hp x => by
    rw [hr r hp, angularW_smul D d a K hp]) hi)
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume)
    (measurableSet_Ici (a := (0 : Fin n → ℝ)))] with x hx
  have he : radialFactor D d a K x • D (angularW D d a K x) = D x := by
    rw [← map_smul, radial_smul_angularW hM hn hK hx]
  rw [← mul_assoc, ← he, Finset.mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul, mul_left_comm]

/-- The direct large-energy estimate uses the angular coordinates, with no
loss from division by the first radial moment. -/
theorem g_mean_large (hM : Signed (gram D d a) K)
    (hn : 0 < (n : ℝ)) (hK : 0 < K) (hq : 0 ≤ q) (he : energy (gram D d a) K D ≤ q^2)
    (hm : ∀ i, Measurable (fun x => g x i))
    (hb : ∀ i, ∀ᵐ x ∂orthant (Fin n), |g x i| ≤ eps) :
    let ρ := density (gram D d a) K
    |∫ x, (∑ i, g x i * D (angularW D d a K x) i) * ρ x ∂orthant (Fin n)| ≤
      Real.sqrt n * eps * q := by
  let ρ := density (gram D d a) K
  let X := fun x => D (angularW D d a K x)
  have hp : 0 ≤ eps := by norm_num [eps]
  have h := density_law hM (gram_continuous D d a) hK (by simpa using hn) D
  obtain ⟨_, hi, hs⟩ := angular_dot_data hM hn hK hm hb
  have ht := integral_cs hi (hs.const_mul (n * eps^2)) h.finite (by
    filter_upwards [dot_square X hb] with x hbound
    have hr : 0 ≤ ρ x := (h.pos x).le
    refine ⟨by positivity, hr, ?_⟩
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right hbound (sq_nonneg (ρ x))).trans_eq (by
      change _ = n * eps^2 * ((∑ i, X x i ^ 2) * ρ x) * ρ x
      ring))
  have hv : (∫ x, (∑ i, X x i ^ 2) * ρ x ∂orthant (Fin n)) ≤ q^2 :=
    (angularW_energy hM hn hK D).trans_le he
  rw [integral_const_mul, h.prob, mul_one] at ht
  apply abs_le_of_sq_le_sq _ (by positivity)
  exact ht.trans ((mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq (by
    simp only [mul_pow, Real.sq_sqrt hn.le]))

end

end SphericalCovering.AngularLoss
