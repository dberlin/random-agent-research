module

public import AngularDistortion

@[expose] public section
namespace SphericalCovering.AngularLoss
open Module Finset MeasureTheory
variable {n : ℕ} {d a K : ℝ} {D : Operator (Fin n)}

/-- Removing radial fluctuations can only decrease a fourth moment.
Use the tangent to the square at the angular value and integrate the
mixed term by equipartition. -/
theorem angular_fourth (hm : Signed (gram (0 : Operator (Fin n)) d a) K)
    (hn : 0 < (n:ℝ)) (hK : 0 < K) (D : Operator (Fin n)) :
    let τ := density (gram (0 : Operator (Fin n)) d a) K
    let F := fun w => deformationSq D (angularW 0 d a K w)^2
    Integrable (fun w => F w * τ w) (orthant (Fin n)) ∧
      (∫ w, F w * τ w ∂orthant (Fin n)) ≤ 12 * energy (gram 0 d a) K D ^ 2 := by
  intro τ F
  have hl := density_law hm (gram_continuous _ _ _) hK (by simpa using hn) D
  have hc := (deformationSq_continuous D).pow 2
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Fin n → ℝ) (n:ℝ)).bddAbove_image hc.continuousOn
  have hf : Measurable F := hc.measurable.comp
    ((measurable_const.div (gramQuadratic_continuous 0 d a).sqrt.measurable).smul measurable_id)
  have hi : Integrable (fun x => F x * τ x) (orthant (Fin n)) := by
    refine (hl.finite.const_mul C).mono' (hf.mul hl.cont.measurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ici (a := (0 : Fin n → ℝ)))] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (hl.pos x).le)]
    apply mul_le_mul_of_nonneg_right _ (hl.pos x).le
    exact hC ⟨angularW 0 d a K x,Metric.mem_closedBall.mpr (by
      rw [dist_zero_right]; exact angularW_norm_le hm hn hK hx), rfl⟩
  obtain ⟨hr,hr'⟩ := orthant_radial_moment hm hn hK hf (fun _ => sq_nonneg _)
    (by intro r hr x; unfold F; rw [angularW_smul 0 d a K hr]) hi
  obtain ⟨hg,hg'⟩ := gram_fourth hm hK (by simpa using hn) D
  refine ⟨hi, le_trans ?_ hg'⟩
  have h := integral_mono_ae (hr.const_mul 2) ((hi.add hg).const_mul ((n:ℝ)*K)) (by
    filter_upwards [ae_restrict_mem (measurableSet_Ici (a := (0 : Fin n → ℝ)))] with w hw
    have he : gramQuadratic 0 d a w * deformationSq D (angularW 0 d a K w) = n*K*deformationSq D w := by
      by_cases hz : w = 0
      · simp [hz,gramQuadratic,deformationSq]
      have hq := angularW_quadratic hm hn hK hw hz
      rw [angularW,gramQuadratic_smul] at hq
      have hd (r : ℝ) : deformationSq D (r • w) = r^2 * deformationSq D w := by
        simp only [deformationSq,map_smul,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]
      rw [angularW,hd,mul_left_comm,← mul_assoc,hq]
    change 2*(gramQuadratic 0 d a w * (F w * τ w)) ≤ n*K*(F w * τ w + deformationSq D w^2 * τ w)
    have ht : 0 < τ w := hl.pos w
    unfold F
    linear_combination 2 * deformationSq D (angularW 0 d a K w) * τ w * he +
      (n*K) * τ w * sq_nonneg (deformationSq D (angularW 0 d a K w) - deformationSq D w))
  simp only [Pi.add_apply] at h
  rw [integral_const_mul,hr',integral_const_mul,integral_add hi hg] at h
  apply le_of_mul_le_mul_left _ (mul_pos hn hK)
  unfold τ at *
  linarith only [h]

private theorem site_fourth (hs : SymmetricDeformation D) (hz : ZeroDiagonal D)
    (hd : 0 < d) (ha : 0 ≤ a) (hk : d + (n:ℝ)*a = K) (hK : 0 < K)
    (hn : 41 ≤ (n:ℝ)) (i : Fin n) :
    let τ := density (gram (0 : Operator (Fin n)) d a) K
    Integrable (fun w => exitH D d a i w ^ 4 * τ w) (orthant (Fin n)) ∧
      (n*K*d)^2 * (∫ w, exitH D d a i w ^ 4 * τ w ∂orthant (Fin n)) ≤
        18 * energy (gram 0 d a) K D ^ 2 := by
  intro τ
  have hn' : 0 < (n:ℝ) := by linarith
  have hm : Signed (gram (0 : Operator (Fin n)) d a) K :=
    regular_signed hd.le (by rwa [Fintype.card_fin])
  have hl := density_law hm (gram_continuous 0 d a) hK (by simpa using hn') D
  have hg : Continuous (fun v => (deformationForm D v / (n*K))^4) :=
    ((deformationForm_continuous D).div_const _).pow 4
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Fin n → ℝ) (n:ℝ)).bddAbove_image hg.continuousOn
  let F := fun w => exitH D d a i w ^ 4
  have hf := (exitH_measurable D d a i).pow_const 4
  have hi : Integrable (fun w => F w * τ w) (orthant (Fin n)) := by
    refine (hl.finite.const_mul C).mono' (hf.mul hl.cont.measurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ici (a := (0 : Fin n → ℝ)))] with w hw
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (show 0 ≤ F w by unfold F; positivity) (hl.pos w).le)]
    apply mul_le_mul_of_nonneg_right _ (hl.pos w).le
    refine hC ⟨angularW 0 d a K (deleteCoord i w),Metric.mem_closedBall.mpr ?_,?_⟩
    · rw [dist_zero_right]
      exact angularW_norm_le hm hn' hK (deleteCoord_nonneg i hw)
    dsimp only
    rw [normalized_form hd.le hk hK D i hw,mul_div_cancel_left₀ _ (mul_pos hn' hK).ne']
  obtain ⟨hj,hret⟩ := exit_retention hd.le ha hk hK i (F := F) hf
    (by intro w; unfold F; positivity) (by intro r hr w; unfold F; rw [exitH_smul D d a i w hr.ne'])
    (by intro w; unfold F; rw [exitH_delete]) hi
  obtain ⟨he,he'⟩ := angular_fourth hm hn' hK D
  let b := ((n:ℝ)*K*d)^2
  have h := integral_mono_ae (hj.const_mul (2*b)) ((hi.const_mul b).add he) (by
    filter_upwards [ae_restrict_mem (measurableSet_Ici (a := (0 : Fin n → ℝ)))] with w hw
    have href := exit_reflection_sq hs hz hd ha hk hK hw i
    rw [div_mul_eq_mul_div,le_div_iff₀ hd] at href
    have hp : n*K*d*(exitZSq d a K i w ^ 2 * exitH D d a i w ^ 2) ≤
        deformationSq D (angularW 0 d a K w) := by
      apply le_of_mul_le_mul_left _ (mul_pos hn' hK)
      linarith only [href]
    have hq := pow_le_pow_left₀ (by positivity) hp 2
    change 2*b*(exitZSq d a K i w^2 * F w * τ w) ≤ b*(F w * τ w) +
      deformationSq D (angularW 0 d a K w)^2 * τ w
    have ht : 0 < τ w := hl.pos w
    unfold F b
    linear_combination τ w * hq + ((n:ℝ)*K*d)^2 * exitH D d a i w^4 * τ w *
      sq_nonneg (exitZSq d a K i w ^ 2 - 1))
  simp only [Pi.add_apply] at h
  rw [integral_const_mul,integral_add (hi.const_mul b) he,integral_const_mul] at h
  have hlo : 5/6 ≤ 1-4/(n:ℝ) := by rw [le_sub_comm,div_le_iff₀ hn']; linarith
  have hpos : 0 ≤ ∫ w, F w * τ w ∂orthant (Fin n) :=
    integral_nonneg fun w => mul_nonneg (by unfold F; positivity) (hl.pos w).le
  have h' := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right hlo hpos).trans hret) (show 0 ≤ 2*b by unfold b; positivity)
  refine ⟨hi,?_⟩
  change b * (∫ w, F w * τ w ∂orthant (Fin n)) ≤ _
  unfold τ at *
  linarith only [h,h',he']

/-- (C12), fourth moment, uniform on the three exterior strips. -/
theorem exitH_fourth (hs : SymmetricDeformation D) (hz : ZeroDiagonal D)
    (hd : 0 < d) (ha : 0 ≤ a) (hk : d + (n:ℝ)*a = K) (hK : 0 < K) (hn : 41 ≤ (n:ℝ)) :
    let τ := density (gram (0 : Operator (Fin n)) d a) K
    let H := fun w => (∑ i, exitH D d a i w ^ 2)
    Integrable (fun w => H w ^ 2 * τ w) (orthant (Fin n)) ∧
      (K*d)^2 * (∫ w, H w ^ 2 * τ w ∂orthant (Fin n)) ≤ 18*(energy (gram 0 d a) K D)^2 := by
  intro τ H
  have hn' : 0 < (n:ℝ) := by linarith
  have hm : Signed (gram (0 : Operator (Fin n)) d a) K :=
    regular_signed hd.le (by rwa [Fintype.card_fin])
  have hl := density_law hm (gram_continuous 0 d a) hK (by simpa using hn') D
  have h := site_fourth hs hz hd ha hk hK hn
  have hi := integrable_finsetSum (μ := orthant (Fin n)) univ (fun i _ => (h i).1)
  have hp (w) : H w ^ 2 * τ w ≤ n * ∑ i, exitH D d a i w ^ 4 * τ w := by
    rw [← Finset.sum_mul,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (hl.pos w).le
    have hc := Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin n => (1:ℝ))
      (fun i => exitH D d a i w^2)
    simpa [H,← pow_mul] using hc
  have hj : Integrable (fun w => H w ^ 2 * τ w) (orthant (Fin n)) := by
    have hH : Measurable H := Finset.measurable_fun_sum _ (fun i _ =>
      (exitH_measurable D d a i).pow_const 2)
    exact (hi.const_mul (n:ℝ)).mono' (((hH.pow_const 2).mul hl.cont.measurable).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (hl.pos w).le)]
        exact hp w)
  have he := integral_mono hj (hi.const_mul (n:ℝ)) hp
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => (h i).1)] at he
  have hu := Finset.sum_le_sum (s := univ) (fun i _ => (h i).2)
  simp only [← Finset.mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hu
  refine ⟨hj,?_⟩
  apply le_of_mul_le_mul_left _ hn'
  unfold τ at *
  linear_combination (n:ℝ)*(K*d)^2 * he + hu

end SphericalCovering.AngularLoss
