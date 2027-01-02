module

public import AngularObservable
public import AngularAverage
public import AngularDistortion

/-!
# Transport estimates on the actual deleted directions

Both fields are evaluated on the same orthant input. The scalar Lipschitz
bound is needed only on the unit interval, even for the deformed Gram.
-/

@[expose] public section

namespace SphericalCovering.AngularLoss

open Module Finset MeasureTheory

noncomputable section

variable {n : ℕ} {K d a : ℝ} {D : Operator (Fin n)} {f : ℝ → ℝ}

def exitField (D : Operator (Fin n)) (d a K : ℝ) (f : ℝ → ℝ) (w : Fin n → ℝ)
    (i : Fin n) : ℝ := f (exitT D d a K i w)

theorem exitField_measurable (D : Operator (Fin n)) (d a K : ℝ) (hf : Measurable f)
    (i : Fin n) : Measurable (fun w => exitField D d a K f w i) := by
  have hw : Measurable (angularW D d a K) :=
    (measurable_const.div (gramQuadratic_continuous D d a).sqrt.measurable).smul measurable_id
  have hv := hw.comp (deleteCoord_measurable i)
  exact hf.comp ((Finset.measurable_fun_sum univ fun j _ =>
    (measurable_pi_apply j).comp hv).div_const _)

theorem exitField_perm (d a K : ℝ) (f : ℝ → ℝ) (σ : Equiv.Perm (Fin n))
    (w : Fin n → ℝ) (i : Fin n) :
    exitField 0 d a K f (fun j => w (σ j)) i = exitField 0 d a K f w (σ i) := by
  let v := deleteCoord (σ i) w
  have hd : deleteCoord i (fun j => w (σ j)) = fun j => v (σ j) := by
    funext j
    simp only [v, deleteCoord_apply, EmbeddingLike.apply_eq_iff_eq]
  have hq : gramQuadratic 0 d a (fun j => v (σ j)) = gramQuadratic 0 d a v := by
    rw [regular_quadratic, regular_quadratic, Equiv.sum_comp σ v,
      Equiv.sum_comp σ (fun j => v j ^ 2)]
  unfold exitField exitT angularW
  rw [hd, hq]
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, Equiv.sum_comp σ v, v]

theorem exitField_smul (D : Operator (Fin n)) (d a K : ℝ) (f : ℝ → ℝ)
    (r : ℝ) (hr : 0 < r) (w : Fin n → ℝ) :
    exitField D d a K f (r • w) = exitField D d a K f w := by
  funext i
  exact congrArg f (exitT_smul D d a K i w hr)

theorem exitField_error_coordinate (hm : Signed (gram D d a) K) (hd : 0 ≤ d)
    (hk : d + n*a = K) (hK : 0 < K) (hf : Measurable f)
    (hlip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |f x - f y| ≤ eps * |x-y|) (i : Fin n) :
    let τ := density (gram (0 : Operator (Fin n)) d a) K
    let Δ := fun w => exitField D d a K f w i - exitField 0 d a K f w i
    Integrable (fun w => Δ w ^ 2 * τ w) (orthant (Fin n)) ∧
    (∫ w, Δ w ^ 2 * τ w ∂orthant (Fin n)) ≤
      eps^2 * ∫ w, exitH D d a i w ^ 2 * τ w ∂orthant (Fin n) := by
  intro τ Δ
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have h₀ : Signed (gram (0 : Operator (Fin n)) d a) K :=
    regular_signed hd (by rwa [Fintype.card_fin])
  have hτ := density_law h₀ (gram_continuous 0 d a) hK (by simpa using hn) D
  have hi := (exitH_sq_integrable hd hk hK D i).const_mul (eps^2)
  have hb : ∀ᵐ w ∂orthant (Fin n), Δ w ^ 2 * τ w ≤ eps^2 * (exitH D d a i w ^ 2 * τ w) := by
    filter_upwards [ae_restrict_mem (μ := volume)
      (measurableSet_Ici (a := (0 : Fin n → ℝ)))] with w hw
    have ht : |Δ w| ≤ eps * |exitH D d a i w| :=
      (hlip _ (exitT_bounds hm hK hw i) _ (exitT_bounds h₀ hK hw i)).trans
        (mul_le_mul_of_nonneg_left (exitT_comparison hm hd hk hK hw i).1 (by norm_num [eps]))
    have hs := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs, mul_pow, sq_abs] at hs
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hs (hτ.pos w).le
  have hΔ : Measurable Δ :=
    (exitField_measurable D d a K hf i).sub (exitField_measurable 0 d a K hf i)
  have hδ : Integrable (fun w => Δ w ^ 2 * τ w) (orthant (Fin n)) := by
    refine hi.mono' (((hΔ.pow_const 2).mul hτ.cont.measurable).aestronglyMeasurable) ?_
    filter_upwards [hb] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hτ.pos w).le)]
    exact hw
  rw [← integral_const_mul]
  exact ⟨hδ, integral_mono_ae hδ hi hb⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B : Basis (Fin n) ℝ E} {r : ℝ} {R : Band}

/-- The field error required by both the centered and the deformation terms. -/
theorem exitField_error (hr : R.Covers n K) (hs : SignedCondition B r)
    (hK : K = n * Real.cos r ^ 2) (hu : ∀ i, ‖B i‖ = 1) (hf : Measurable f)
    (hlip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |f x - f y| ≤ eps * |x-y|) :
    let d := regularD n K
    let a := regularA n K
    let D := chamberDeformation B d a
    let τ := density (gram (0 : Operator (Fin n)) d a) K
    let q₂ := energy (gram D d a) K D
    q₂ ≤ 1/25 →
    (∑ i, ∫ w, (exitField D d a K f w i - exitField 0 d a K f w i)^2 * τ w
      ∂orthant (Fin n)) ≤ 4 * eps^2 * q₂ := by
  intro d a D τ q₂ hsmall
  obtain ⟨hn, hk, _, hd, _, _, he⟩ := hr.bounds
  have hp : 0 < K := by linarith
  have hd' : 0 ≤ d := by unfold d; linarith
  have hm := chamber_signed hs hK d a
  have hq : 0 ≤ q₂ := (density_law hm (gram_continuous D d a) hp
    (by rw [Fintype.card_fin]; linarith) D).nonneg
  refine (sum_le_sum (s := univ) (fun i _ =>
    (exitField_error_coordinate hm hd' he hp hf hlip i).2)).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (chamber_exitH hr hs hK hu hsmall)
    (sq_nonneg eps)).trans ?_
  linarith only [mul_nonneg (sq_nonneg eps) hq]

/-- Both branches of the centered `j₀` estimate with scalar hypotheses only. -/
theorem chamber_j_mean (hr : R.Covers n K) (hs : SignedCondition B r)
    (hK : K = n * Real.cos r ^ 2) (hu : ∀ i, ‖B i‖ = 1) (hf : Measurable f)
    (hlip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |f x - f y| ≤ eps * |x-y|) {c : ℝ}
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t + c| ≤ eps) (hc : |c| ≤ eps)
    (hcenter : let d := regularD n K
               let a := regularA n K
               let τ := density (gram (0 : Operator (Fin n)) d a) K
               ∀ i : Fin n, (∫ w, exitField 0 d a K f w i * τ w ∂orthant (Fin n)) = 0) :
    let d := regularD n K
    let a := regularA n K
    let D := chamberDeformation B d a
    let ρ := density (gram D d a) K
    let q := Real.sqrt (energy (gram D d a) K D)
    let J := ∑ i, (∫ w, exitField D d a K f w i * ρ w ∂orthant (Fin n)) ^ 2
    if q ≤ 1/5 then J ≤ ((64/100 * Real.sqrt n + 2) * eps * q)^2
    else J ≤ (2 * Real.sqrt n * eps)^2 := by
  intro d a D ρ q J
  obtain ⟨hn, hk, _, hd, _, hkd, he⟩ := hr.bounds
  have hn' : 0 < (Fintype.card (Fin n) : ℝ) := by rw [Fintype.card_fin]; linarith
  have hp : 0 < K := by linarith
  have hd' : 0 ≤ d := by unfold d; linarith
  have hm := chamber_signed hs hK d a
  have hm₀ : Signed (gram (0 : Operator (Fin n)) d a) K :=
    regular_signed hd' (by rwa [Fintype.card_fin])
  have h := density_law hm (gram_continuous D d a) hp hn' D
  have h₀ := density_law hm₀ (gram_continuous 0 d a) hp hn' D
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have heq : q^2 = energy (gram D d a) K D := Real.sq_sqrt h.nonneg
  have hbound {A : Operator (Fin n)} (hh : Signed (gram A d a) K) (i : Fin n) :
      ∀ᵐ w ∂orthant (Fin n), |exitField A d a K f w i + c| ≤ eps := by
    filter_upwards [ae_restrict_mem (μ := volume)
      (measurableSet_Ici (a := (0 : Fin n → ℝ)))] with w hw
    exact hb _ (exitT_bounds hh hp hw i)
  split
  · rename_i hsml
    have hsmall : energy (gram D d a) K D ≤ 1/25 := by
      rw [← heq]
      exact (pow_le_pow_left₀ hq hsml 2).trans_eq (by norm_num)
    exact j_mean_small h h₀ hq hkd ((chamber_change_of_law hr hs hK).1.trans_eq heq.symm)
      (exitField_measurable D d a K hf) (exitField_measurable 0 d a K hf)
      (hbound hm) (hbound hm₀) hcenter
      ((exitField_error hr hs hK hu hf hlip hsmall).trans_eq (by rw [heq]))
  · refine j_mean_large h (exitField_measurable D d a K hf) (fun i => ?_)
    filter_upwards [hbound hm i] with w hw
    rw [abs_le] at hw hc ⊢
    constructor <;> linarith only [hw, hc]

/-- The signed angular deformation term, including the permutation average
under the reference law and the actual first radial moment. -/
theorem chamber_g_mean (hr : R.Covers n K) (hs : SignedCondition B r)
    (hK : K = n * Real.cos r ^ 2) (hu : ∀ i, ‖B i‖ = 1) (hf : Measurable f)
    (hlip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |f x - f y| ≤ eps * |x-y|) (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t| ≤ eps) :
    let d := regularD n K
    let a := regularA n K
    let D := chamberDeformation B d a
    let ρ := density (gram D d a) K
    let q := Real.sqrt (energy (gram D d a) K D)
    let G := ∫ w, (∑ i, exitField D d a K f w i * D (angularW D d a K w) i) * ρ w
      ∂orthant (Fin n)
    if q ≤ 1/5 then
      -(eps * ((32/100 * Real.sqrt (10*n) + 4) / radialScale n) * q^2) -
        eps * (Real.sqrt (K/d) / radialScale n) * (∑ i, D 1 i) ≤ G
    else -(Real.sqrt n * eps * q) ≤ G := by
  intro d a D ρ q G
  obtain ⟨hn, hk, _, hd, _, hkd, he⟩ := hr.bounds
  have hn' : 0 < (Fintype.card (Fin n) : ℝ) := by rw [Fintype.card_fin]; linarith
  have hn₀ : 0 < (n : ℝ) := by linarith
  have hp : 0 < K := by linarith
  have hd' : 0 < d := by unfold d; linarith
  have ha : 0 ≤ a := div_nonneg (by linarith) (by linarith)
  have he' : d + (Fintype.card (Fin n) : ℝ)*a = K := by rwa [Fintype.card_fin]
  have hm := chamber_signed hs hK d a
  have hm₀ := regular_signed hd'.le he'
  have h := density_law hm (gram_continuous D d a) hp hn' D
  have h₀ := density_law hm₀ (gram_continuous 0 d a) hp hn' D
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have heq : q^2 = energy (gram D d a) K D := Real.sq_sqrt h.nonneg
  have hbound {A : Operator (Fin n)} (hh : Signed (gram A d a) K) (i : Fin n) :
      ∀ᵐ w ∂orthant (Fin n), |exitField A d a K f w i| ≤ eps := by
    filter_upwards [ae_restrict_mem (μ := volume)
      (measurableSet_Ici (a := (0 : Fin n → ℝ)))] with w hw
    exact hb _ (exitT_bounds hh hp hw i)
  have hmeas := exitField_measurable D d a K hf
  split
  · rename_i hsml
    have hsmall : energy (gram D d a) K D ≤ 1/25 := by
      rw [← heq]
      exact (pow_le_pow_left₀ hq hsml 2).trans_eq (by norm_num)
    have hmeas₀ := exitField_measurable (0 : Operator (Fin n)) d a K hf
    have hc := chamber_change_of_law hr hs hK
    have hstar : energy (gram 0 d a) K D ≤ 3*q^2 := by
      rw [heq]
      exact (hc.2 hsmall).1
    have ht := g_mean_small h h₀ heq.ge hstar hkd (hc.1.trans_eq heq.symm)
      hmeas hmeas₀ (hbound hm) (hbound hm₀)
      ((exitField_error hr hs hK hu hf hlip hsmall).trans_eq (by rw [heq]))
    have hda : d + a = 1 := by
      unfold d a regularD regularA
      have hn1 : 0 < (n : ℝ) - 1 := by linarith
      field_simp
      ring
    have hU : 0 ≤ ∑ i, D 1 i := by simpa using signed_shift hm hd'.le he' hn' 1 1
    have hreg := (regular_average_bound hm₀ (by linarith) hp hd' ha
      (chamber_zero_diagonal hu hda) hU hmeas₀
      (fun σ w _ i => exitField_perm d a K f σ w i)
      (fun w hw i => hb _ (exitT_bounds hm₀ hp hw i))).2
    have hrad := g_radial_mean hm hn₀ hp hmeas (hbound hm) (exitField_smul D d a K f)
    rw [hrad] at ht
    have hσ : 0 < radialScale n := by
      apply lt_of_lt_of_le _ (radialScale_bounds hn₀).1
      exact sub_pos.mpr ((div_lt_iff₀ hn₀).mpr (by linarith))
    apply le_of_mul_le_mul_left _ hσ
    have hl : radialScale n * (-(eps * ((32/100 * Real.sqrt (10*n) + 4) / radialScale n) *
        q^2) - eps * (Real.sqrt (K/d) / radialScale n) * (∑ i, D 1 i)) =
        -((32/100 * Real.sqrt (10*n) + 4) * eps * q^2) - Real.sqrt (K/d) * eps * ∑ i, D 1 i := by
      field_simp
    rw [hl]
    unfold G ρ
    linarith only [(abs_le.mp ht).1, (abs_le.mp hreg).1]
  · exact (abs_le.mp (g_mean_large hm hn₀ hp hq heq.ge hmeas (hbound hm))).1

end

end SphericalCovering.AngularLoss
