module

public import AngularFields
public import AngularLinear
public import AngularTilt

/-!
# Taylor comparison for the diagonal exit price

The scalar field is `F - 1 + eps`. The translation keeps both comparison
fields nonnegative and cancels when their normalized means are subtracted.
-/

@[expose] public section

namespace SphericalCovering.AngularLoss

open MeasureTheory Finset Module

noncomputable section

variable {n : ℕ} {K d a : ℝ} {D : Operator (Fin n)} {f f' : ℝ → ℝ}

private def total (D : Operator (Fin n)) (d a K : ℝ) (f : ℝ → ℝ) (w : Fin n → ℝ) :=
  ∑ i, exitField D d a K f w i

private theorem total_measurable (D : Operator (Fin n)) (d a K : ℝ) (hf : Measurable f) :
    Measurable (total D d a K f) :=
  Finset.measurable_fun_sum _ fun i _ => exitField_measurable D d a K hf i

private theorem total_bounds (hM : Signed (gram D d a) K) (hK : 0 < K)
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f t ∧ f t ≤ 2*eps)
    (w : Fin n → ℝ) (hw : 0 ≤ w) :
    0 ≤ total D d a K f w ∧ total D d a K f w ≤ 2*n*eps := by
  have h (i) := hb _ (exitT_bounds hM hK hw i)
  refine ⟨sum_nonneg fun i _ => (h i).1,
    (sum_le_sum (s := univ) fun i _ => (h i).2).trans_eq ?_⟩
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem total_mean {A : Operator (Fin n)} {ρ : (Fin n → ℝ) → ℝ} {E : ℝ}
    (h : Law ρ A E) (hM : Signed (gram D d a) K) (hK : 0 < K) (hf : Measurable f)
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f t ∧ f t ≤ 2*eps) :
    Integrable (fun w => total D d a K f w * ρ w) (orthant (Fin n)) ∧
    0 ≤ (∫ w, total D d a K f w * ρ w ∂orthant (Fin n)) ∧
    (∫ w, total D d a K f w * ρ w ∂orthant (Fin n)) ≤ 2*n*eps := by
  have hp : ∀ᵐ w ∂orthant (Fin n), 0 ≤ total D d a K f w * ρ w ∧
      total D d a K f w * ρ w ≤ 2*n*eps * ρ w := by
    filter_upwards [ae_restrict_mem (measurableSet_Ici (a := (0 : Fin n → ℝ)))] with w hw
    obtain ⟨hl, hu⟩ := total_bounds hM hK hb w hw
    exact ⟨mul_nonneg hl (h.pos w).le, mul_le_mul_of_nonneg_right hu (h.pos w).le⟩
  have hi : Integrable (fun w => total D d a K f w * ρ w) (orthant (Fin n)) := by
    refine (h.finite.const_mul (2*n*eps)).mono'
      ((total_measurable D d a K hf).mul h.cont.measurable).aestronglyMeasurable ?_
    filter_upwards [hp] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg hw.1]
    exact hw.2
  refine ⟨hi, integral_nonneg_of_ae (hp.mono fun _ hw => hw.1), ?_⟩
  have ht := integral_mono_ae hi (h.finite.const_mul (2*n*eps)) (hp.mono fun _ hw => hw.2)
  rwa [integral_const_mul, h.prob, mul_one] at ht

private theorem total_error (hM : Signed (gram D d a) K) (hd : 0 ≤ d) (hk : d + n*a = K)
    (hK : 0 < K) (hf : Measurable f)
    (hlip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |f x - f y| ≤ eps * |x-y|) :
    let τ := density (gram (0 : Operator (Fin n)) d a) K
    (∫ w, (total D d a K f w - total 0 d a K f w)^2 * τ w ∂orthant (Fin n)) ≤
      n * ∑ i, ∫ w, (exitField D d a K f w i - exitField 0 d a K f w i)^2 * τ w
        ∂orthant (Fin n) := by
  intro τ
  have hp (w) : 0 ≤ τ w :=
    div_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => (Real.exp_pos _).le)
  let δ := fun i w => exitField D d a K f w i - exitField 0 d a K f w i
  have hi (i) : Integrable (fun w => δ i w ^ 2 * τ w) (orthant (Fin n)) :=
    (exitField_error_coordinate hM hd hk hK hf hlip i).1
  have hs := integrable_finsetSum univ fun i _ => hi i
  have ht (w) : (total D d a K f w - total 0 d a K f w)^2 * τ w ≤
      n * ∑ i, δ i w ^ 2 * τ w := by
    have hc := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin n => (1 : ℝ)) (fun i => δ i w)
    simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hc
    unfold total
    rw [← sum_sub_distrib, ← Finset.sum_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hc (hp w)
  have hm := (total_measurable D d a K hf).sub (total_measurable 0 d a K hf)
  have hτ : Measurable τ := ((weight_continuous (gram_continuous 0 d a) K).div_const _).measurable
  have hδ : Integrable (fun w => (total D d a K f w - total 0 d a K f w)^2 * τ w)
      (orthant (Fin n)) := by
    refine (hs.const_mul (n : ℝ)).mono' (((hm.pow_const 2).mul hτ).aestronglyMeasurable) ?_
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hp w))]
    exact ht w
  have h := integral_mono hδ (hs.const_mul (n : ℝ)) ht
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi i)] at h
  exact h

private theorem taylor_coordinate {t s u : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hb' : ∀ y ∈ Set.Icc (0 : ℝ) 1, |f' y| ≤ eps)
    (htaylor : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Set.Icc (0 : ℝ) 1,
      f y + f' y * (z-y) - eps/2 * (z-y)^2 ≤ f z)
    (hδ : |s-t| ≤ |u|) (hr : |s-t+t*u/2| ≤ u^2) :
    f t - (f' t * t) * u / 2 - (3/2*eps)*u^2 ≤ f s := by
  have he : 0 ≤ eps := by norm_num [eps]
  have he₁ : |f' t * (s-t+t*u/2)| ≤ eps * u^2 := by
    rw [abs_mul]
    exact mul_le_mul (hb' t ht) hr (abs_nonneg _) he
  linarith only [htaylor t ht s hs, (abs_le.mp he₁).1,
    mul_le_mul_of_nonneg_left (sq_le_sq.mpr hδ) he]

/-- The first-order change in the regular expectation is controlled by
the row sum, and the remainder by the summed distortion. -/
private theorem regular_taylor (hM : Signed (gram D d a) K)
    (hn : 1 < (n : ℝ)) (hK : 0 < K) (hd : 0 < d) (ha : 0 ≤ a)
    (hk : d + n*a = K) (hz : ZeroDiagonal D)
    (hf : Measurable f) (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f t ∧ f t ≤ 2*eps)
    (hf' : Measurable f') (hb' : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f' t| ≤ eps)
    (htaylor : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      f t + f' t * (s-t) - eps/2 * (s-t)^2 ≤ f s) :
    let τ := density (gram (0 : Operator (Fin n)) d a) K
    (∫ w, total 0 d a K f w * τ w ∂orthant (Fin n)) - eps/(2*d)*(∑ i, D 1 i) -
      (3/2*eps)*(∑ i, ∫ w, exitH D d a i w ^ 2 * τ w ∂orthant (Fin n)) ≤
      ∫ w, total D d a K f w * τ w ∂orthant (Fin n) := by
  intro τ
  have hn' : 0 < (Fintype.card (Fin n) : ℝ) := by rw [Fintype.card_fin]; linarith
  have he : d + (Fintype.card (Fin n) : ℝ)*a = K := by rwa [Fintype.card_fin]
  have hU : 0 ≤ ∑ i, D 1 i := by simpa using signed_shift hM hd.le he hn' 1 1
  have hr := regular_signed hd.le he
  have h := density_law hr (gram_continuous 0 d a) hK hn' D
  let P := exitField (0 : Operator (Fin n)) d a K (fun t => f' t * t)
  have hp (w) (hw : 0 ≤ w) (i) : |P w i| ≤ eps := by
    have ht := exitT_bounds hr hK hw i
    unfold P exitField
    rw [abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) ht.2).trans (hb' _ ht)
  obtain ⟨hiP, hP⟩ := linear_exit_average hr hn hK hd ha hz hU (P := P)
    (exitField_measurable 0 d a K (hf'.mul measurable_id))
    (exitField_perm d a K _) hp
  have hi := (total_mean h hM hK hf hb).1
  have hi₀ := (total_mean h hr hK hf hb).1
  have hih (i) := exitH_sq_integrable hd.le hk hK D i
  have hiS := integrable_finsetSum univ fun i _ => hih i
  have ht := integral_mono_ae ((hi₀.sub (hiP.div_const 2)).sub (hiS.const_mul (3/2*eps))) hi
    (by
      filter_upwards [ae_restrict_mem (measurableSet_Ici (a := (0 : Fin n → ℝ)))] with w hw
      have hw' : 0 ≤ w := hw
      have hcoord (i) : exitField 0 d a K f w i - P w i * exitH D d a i w / 2 -
          (3/2*eps)*exitH D d a i w ^ 2 ≤ exitField D d a K f w i := by
        obtain ⟨hδ, hr'⟩ := exitT_comparison hM hd.le hk hK hw' i
        exact taylor_coordinate (exitT_bounds hr hK hw' i) (exitT_bounds hM hK hw' i)
          hb' htaylor hδ hr'
      have hw₁ := mul_le_mul_of_nonneg_right (sum_le_sum (s := univ) fun i _ => hcoord i)
        (h.pos w).le
      rw [sum_sub_distrib, sum_sub_distrib, ← sum_div, ← Finset.mul_sum] at hw₁
      simp only [Pi.sub_apply]
      rw [← Finset.sum_mul]
      unfold total
      linarith only [hw₁])
  simp only [Pi.sub_apply] at ht
  rw [integral_sub (hi₀.sub' (hiP.div_const 2)) (hiS.const_mul _),
    integral_sub hi₀ (hiP.div_const 2), integral_div, integral_const_mul,
    integral_finsetSum _ (fun i _ => hih i)] at ht
  rw [show eps / (2*d) * (∑ i, D 1 i) = (eps/d * ∑ i, D 1 i) / 2 by ring]
  unfold τ
  linarith only [ht, (abs_le.mp hP).2]

/-- The diagonal price change on the actual exits, with the same energy
split as `Transport`. The constant used to make the scalar field nonnegative
does not occur in the resulting lower bound. -/
theorem chamber_f_mean {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B : Basis (Fin n) ℝ E} {r : ℝ} {R : Band}
    (hr : R.Covers n K) (hs : SignedCondition B r) (hK : K = n * Real.cos r ^ 2)
    (hu : ∀ i, ‖B i‖ = 1) (hf : Measurable f)
    (hlip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |f x - f y| ≤ eps * |x-y|)
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f t ∧ f t ≤ 2*eps)
    (hf' : Measurable f') (hb' : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f' t| ≤ eps)
    (htaylor : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      f t + f' t * (s-t) - eps/2 * (s-t)^2 ≤ f s) :
    let d := regularD n K
    let a := regularA n K
    let D := chamberDeformation B d a
    let ρ := density (gram D d a) K
    let τ := density (gram (0 : Operator (Fin n)) d a) K
    let q := Real.sqrt (energy (gram D d a) K D)
    let Δ := (∫ w, (∑ i, exitField D d a K f w i)*ρ w ∂orthant (Fin n)) -
      ∫ w, (∑ i, exitField 0 d a K f w i)*τ w ∂orthant (Fin n)
    if q ≤ 1/5 then
      -(eps * (2*n+6+4*Real.sqrt n/Real.sqrt (K*d)) * q^2) -
        eps*(1/(2*d) + n/d)*(∑ i, D 1 i) ≤ Δ
    else -(2*n*eps) ≤ Δ := by
  intro d a D ρ τ q Δ
  obtain ⟨hn, hk, _, hd, _, hkd, he⟩ := hr.bounds
  have hn' : 0 < (Fintype.card (Fin n) : ℝ) := by rw [Fintype.card_fin]; linarith
  have hn₁ : 1 < (n : ℝ) := by linarith
  have hp : 0 < K := by linarith
  have hd' : 0 < d := by unfold d; linarith
  have ha : 0 ≤ a := div_nonneg (by linarith) (by linarith)
  have hm := chamber_signed hs hK d a
  have hm₀ : Signed (gram (0 : Operator (Fin n)) d a) K :=
    regular_signed hd'.le (by rwa [Fintype.card_fin])
  have h := density_law hm (gram_continuous D d a) hp hn' D
  have h₀ := density_law hm₀ (gram_continuous 0 d a) hp hn' D
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have heq : q^2 = energy (gram D d a) K D := Real.sq_sqrt h.nonneg
  split
  · rename_i hsml
    have hsmall : energy (gram D d a) K D ≤ 1/25 := by
      rw [← heq]
      exact (pow_le_pow_left₀ hq hsml 2).trans_eq (by norm_num)
    have hda : d + a = 1 := by
      unfold d a regularD regularA
      have hn1 : 0 < (n : ℝ) - 1 := by linarith
      field_simp
      ring
    have hz : ZeroDiagonal D := chamber_zero_diagonal hu hda
    have hv (σ : Equiv.Perm (Fin n)) (w : Fin n → ℝ) (_hw : 0 ≤ w) :
        total 0 d a K f (fun j => w (σ j)) = total 0 d a K f w := by
      unfold total
      simp only [exitField_perm]
      exact Equiv.sum_comp σ (exitField 0 d a K f w)
    have hc := chamber_change_of_law hr hs hK
    have hrev : (∫ w, τ w * Real.log (τ w / ρ w) ∂orthant (Fin n)) ≤
        energy (gram D d a) K D := by
      refine (hc.2 hsmall).2.trans ?_
      linarith only [h.nonneg]
    have herr := total_error hm hd'.le he hp hf hlip
    have harg := herr.trans (mul_le_mul_of_nonneg_left (exitField_error hr hs hK hu hf hlip hsmall)
      (Nat.cast_nonneg n))
    have htrans := field_transfer hm hn₁ hp hd' ha he hz (total_measurable D d a K hf)
      (total_measurable 0 d a K hf) hv (total_bounds hm hp hb) (total_bounds hm₀ hp hb)
      hrev hc.1 (harg.trans_eq (by ring))
    have ht := regular_taylor hm hn₁ hp hd' ha he hz hf hb hf' hb' htaylor
    have hdist := mul_le_mul_of_nonneg_left (chamber_exitH hr hs hK hu hsmall)
      (show 0 ≤ 3/2*eps by norm_num [eps])
    rw [heq]
    change _ ≤ (∫ w, total D d a K f w * ρ w ∂orthant (Fin n)) -
      ∫ w, total 0 d a K f w * τ w ∂orthant (Fin n)
    unfold ρ τ
    rw [show eps*(1/(2*d) + n/d)*(∑ i, D 1 i) =
      eps/(2*d)*(∑ i, D 1 i) + (n*eps*(∑ i, D 1 i))/d by ring]
    dsimp only at ht
    linarith only [htrans, ht, hdist, mul_nonneg (show 0 ≤ eps by norm_num [eps]) h.nonneg]
  · have hl := (total_mean h hm hp hf hb).2.1
    have hu₀ := (total_mean h₀ hm₀ hp hf hb).2.2
    change _ ≤ (∫ w, total D d a K f w * ρ w ∂orthant (Fin n)) -
      ∫ w, total 0 d a K f w * τ w ∂orthant (Fin n)
    unfold ρ τ
    linarith only [hl, hu₀]

end

end SphericalCovering.AngularLoss
