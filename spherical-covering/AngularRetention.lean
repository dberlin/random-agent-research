module

public import AngularExit

@[expose] public section

/-! # Retention of a statistic on a deleted direction

A single-coordinate dilation gives weighted equipartition without any
conditional density calculation. For the regular Gram the mixed terms
have nonnegative sign, so the exponential tangent gives a polynomial
minorant on both sides of `r = 1`. Only this polynomial is differentiated. -/

noncomputable section
namespace SphericalCovering.AngularLoss
open Finset MeasureTheory Filter Topology Real

variable {n : ℕ} {K d a : ℝ} {F : (Fin n → ℝ) → ℝ}

private def stretch (i : Fin n) (r : ℝ) : Operator (Fin n) :=
  Matrix.toLin' (Matrix.diagonal fun j => if j = i then r else 1)

private lemma stretch_apply (i : Fin n) (r : ℝ) (x : Fin n → ℝ) (j : Fin n) :
    stretch i r x j = if j = i then r*x i else x j := by
  rw [stretch,Matrix.toLin'_apply,Matrix.mulVec_diagonal]
  split <;> simp_all

private lemma stretch_integral (i : Fin n) {r : ℝ} (hr : 0 < r)
    (hf : Measurable F) (hi : Integrable F (orthant (Fin n))) :
    Integrable (fun x => F (stretch i r x)) (orthant (Fin n)) ∧
    r * (∫ x, F (stretch i r x) ∂orthant (Fin n)) = ∫ x, F x ∂orthant (Fin n) := by
  have hd : LinearMap.det (stretch i r) = r := by
    rw [stretch,LinearMap.det_toLin',Matrix.det_diagonal]
    simp
  have hp : stretch i r ⁻¹' Set.Ici 0 = Set.Ici 0 := by
    ext x
    change 0 ≤ stretch i r x ↔ 0 ≤ x
    constructor
    · intro h j
      have h' : 0 ≤ stretch i r x j := h j
      by_cases hj : j = i
      · subst j; rw [stretch_apply,ite_eq_left rfl] at h'; exact nonneg_of_mul_nonneg_right h' hr
      simpa [stretch_apply,hj] using h'
    intro h j
    change 0 ≤ stretch i r x j
    rw [stretch_apply]
    split
    · exact mul_nonneg hr.le (h i)
    exact h j
  have hm := (stretch i r).continuous_of_finiteDimensional.measurable
  have he : (orthant (Fin n)).map (stretch i r) = ENNReal.ofReal r⁻¹ • orthant (Fin n) := by
    have h := Measure.restrict_map (μ := volume) hm
      (measurableSet_Ici (a := (0 : Fin n → ℝ)))
    rw [hp,map_linearMap_volume_pi_eq_smul_volume_pi (hd.trans_ne hr.ne'),
      hd,abs_of_pos (inv_pos.mpr hr),Measure.restrict_smul] at h
    exact h.symm
  constructor
  · apply (integrable_map_measure hf.aestronglyMeasurable hm.aemeasurable).mp
    rw [he]
    exact hi.smul_measure ENNReal.ofReal_ne_top
  rw [← integral_map hm.aemeasurable hf.aestronglyMeasurable,he,integral_smul_measure,
    ENNReal.toReal_ofReal (inv_pos.mpr hr).le,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]

private def siteEnergy (d a : ℝ) (i : Fin n) (x : Fin n → ℝ) :=
  x i * gram (0 : Operator (Fin n)) d a x i

private lemma site_cont (d a : ℝ) (i : Fin n) : Continuous (siteEnergy d a i) :=
  (continuous_apply i).fun_mul ((continuous_apply i).comp (gram_continuous 0 d a))

private lemma site_bounds (hd : 0 ≤ d) (ha : 0 ≤ a) (i : Fin n) {x : Fin n → ℝ}
    (hx : 0 ≤ x) : 0 ≤ siteEnergy d a i x ∧ siteEnergy d a i x ≤ gramQuadratic 0 d a x := by
  have hs := sum_nonneg (s := univ) (f := x) fun j _ => hx j
  have h (j : Fin n) : 0 ≤ siteEnergy d a j x := by
    simp only [siteEnergy,gram,LinearMap.zero_apply,Pi.zero_apply,zero_add]
    exact mul_nonneg (hx j) (add_nonneg (mul_nonneg hd (hx j)) (mul_nonneg ha hs))
  exact ⟨h i,single_le_sum (f := fun j => siteEnergy d a j x) (fun j _ => h j) (mem_univ i)⟩

private lemma stretch_quad (ha : 0 ≤ a) (d : ℝ) (i : Fin n) (r : ℝ)
    {x : Fin n → ℝ} (hx : 0 ≤ x) :
    gramQuadratic 0 d a (stretch i r x) ≤ gramQuadratic 0 d a x + (r^2-1)*siteEnergy d a i x := by
  have hs : (∑ j, stretch i r x j) = (∑ j, x j) + (r-1)*x i := by
    rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add univ x (mem_univ i),
      stretch_apply,ite_eq_left rfl]
    rw [sum_congr (s₂ := univ.erase i) (g := x) rfl (fun j hj => by
      rw [stretch_apply,ite_eq_right (mem_erase.mp hj).1])]
    ring
  have h2 : (∑ j, stretch i r x j ^ 2) = (∑ j, x j ^ 2) + (r^2-1)*x i^2 := by
    rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add univ (fun j => x j ^ 2) (mem_univ i),
      stretch_apply,ite_eq_left rfl]
    rw [sum_congr (s₂ := univ.erase i) (g := fun j => x j ^ 2) rfl (fun j hj => by
      rw [stretch_apply,ite_eq_right (mem_erase.mp hj).1])]
    ring
  have h := single_le_sum (f := x) (fun j _ => hx j) (mem_univ i)
  rw [regular_quadratic,regular_quadratic,hs,h2]
  simp only [siteEnergy,gram,LinearMap.zero_apply,Pi.zero_apply]
  linarith only [mul_nonneg (mul_nonneg (mul_nonneg ha (hx i)) (sub_nonneg.mpr h))
    (sq_nonneg (r-1))]

private lemma touch {A B : ℝ} (hK : 0 < K)
    (h : ∀ r : ℝ, 0 < r → r*(A+(1-r^2)*(B/(2*K))) ≤ A) : B = K*A := by
  have hm : IsLocalMax (fun r : ℝ => r*(A+(1-r^2)*(B/(2*K)))) 1 := by
    filter_upwards [eventually_gt_nhds zero_lt_one] with r hr
    simpa only [one_pow,sub_self,zero_mul,add_zero,one_mul] using h r hr
  have hd := hm.hasDerivAt_eq_zero ((hasDerivAt_id' (1:ℝ)).mul
    (((((hasDerivAt_id' (1:ℝ)).fun_pow 2).const_sub 1).mul_const (B/(2*K))).const_add A))
  norm_num at hd
  field_simp at hd
  linarith only [hd]

private lemma regular_signed' (hd : 0 ≤ d) (hk : d + (n:ℝ)*a = K) :
    Signed (gram (0 : Operator (Fin n)) d a) K := regular_signed hd (by simpa using hk)

/-- A statistic independent of the rescaled coordinate does not affect the
mean of its energy, even when it depends on the entire deleted direction. -/
theorem orthant_site_moment (hd : 0 ≤ d) (ha : 0 ≤ a) (hk : d + (n:ℝ)*a = K)
    (hK : 0 < K) (i : Fin n) (hf : Measurable F) (hp : ∀ w, 0 ≤ F w)
    (hray : ∀ r : ℝ, 0 < r → ∀ w, F (r • w) = F w)
    (hdel : ∀ w, F (deleteCoord i w) = F w)
    (hi : Integrable (fun w => F w * density (gram 0 d a) K w) (orthant (Fin n))) :
    let τ := density (gram (0 : Operator (Fin n)) d a) K
    Integrable (fun w => (w i * gram 0 d a w i) * (F w*τ w)) (orthant (Fin n)) ∧
    (∫ w, (w i * gram 0 d a w i) * (F w*τ w) ∂orthant (Fin n)) =
      K * ∫ w, F w*τ w ∂orthant (Fin n) := by
  intro τ
  let f := fun w => F w*τ w
  let g := fun w => siteEnergy d a i w * f w
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hm := regular_signed' hd hk
  have hl := density_law hm (gram_continuous _ _ _) hK (by simpa using hn) 0
  have hf' : Measurable f := hf.mul hl.cont.measurable
  have hq := (orthant_radial_moment hm hn hK hf hp hray hi).1
  have hg : Integrable g (orthant (Fin n)) := by
    apply hq.mono' ((site_cont d a i).measurable.mul hf').aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ici (a := (0 : Fin n → ℝ)))] with w hw
    obtain ⟨hs,hs'⟩ := site_bounds hd ha i hw
    have h0 := mul_nonneg (hp w) (hl.pos w).le
    change ‖siteEnergy d a i w * (F w * density (gram 0 d a) K w)‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hs h0)]
    exact mul_le_mul_of_nonneg_right hs' h0
  refine ⟨hg,touch hK fun r hr => ?_⟩
  obtain ⟨hir,her⟩ := stretch_integral i hr hf' hi
  have h : ∀ᵐ x ∂orthant (Fin n), f x + (1-r^2)*(g x/(2*K)) ≤ f (stretch i r x) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ici (a := (0 : Fin n → ℝ)))] with x hx
    have he : F (stretch i r x) = F x := by
      rw [← hdel (stretch i r x),← hdel x]
      congr 1
      funext j
      simp only [deleteCoord_apply,stretch_apply]
      split <;> rfl
    let c := (1-r^2)*siteEnergy d a i x/(2*K)
    have hτ : Real.exp c * τ x ≤ τ (stretch i r x) := by
      have hm' := mass_pos hm (gram_continuous _ _ _) hK (by simpa using hn)
      unfold τ density weight
      rw [← mul_div_assoc,← Real.exp_add]
      apply div_le_div_of_nonneg_right _ hm'.le
      rw [Real.exp_le_exp]
      change c + -gramQuadratic 0 d a x/(2*K) ≤ -gramQuadratic 0 d a (stretch i r x)/(2*K)
      unfold c
      rw [← add_div,div_le_div_iff_of_pos_right (by positivity)]
      linarith only [stretch_quad ha d i r hx]
    have he' := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
      (Real.add_one_le_exp c) (hl.pos x).le).trans hτ) (hp x)
    change F x*((c+1)*τ x) ≤ F x*τ (stretch i r x) at he'
    unfold g f
    rw [he]
    exact le_trans (le_of_eq (by unfold c; ring)) he'
  have h' := integral_mono_ae (hi.add ((hg.div_const (2*K)).const_mul (1-r^2))) hir h
  simp only [Pi.add_apply] at h'
  rw [integral_add hi ((hg.div_const (2*K)).const_mul (1-r^2)),integral_const_mul,integral_div] at h'
  exact (mul_le_mul_of_nonneg_left h' hr.le).trans_eq her

private lemma deleted_quad (hd : 0 ≤ d) (ha : 0 ≤ a) (i : Fin n) {x : Fin n → ℝ}
    (hx : 0 ≤ x) :
    gramQuadratic 0 d a (deleteCoord i x) ≤ gramQuadratic 0 d a x ∧
    gramQuadratic 0 d a x - 2*siteEnergy d a i x ≤ gramQuadratic 0 d a (deleteCoord i x) := by
  have he : stretch i 0 x = deleteCoord i x := by
    funext j; simp [stretch_apply,deleteCoord_apply]
  have h := stretch_quad ha d i 0 hx
  rw [he] at h
  constructor
  · linarith only [h,(site_bounds hd ha i hx).1]
  have hs : (∑ j, deleteCoord i x j) = (∑ j, x j) - x i := by
    simp [deleteCoord,Pi.single_apply,sum_sub_distrib]
  have h2 : (∑ j, deleteCoord i x j ^ 2) = (∑ j, x j ^ 2) - x i^2 := by
    rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add univ (fun j => x j ^ 2) (mem_univ i)]
    rw [deleteCoord_apply i i,ite_eq_left rfl,zero_pow (by decide : 2 ≠ 0),add_zero,add_sub_cancel_right]
    exact sum_congr rfl fun j hj => by rw [deleteCoord_apply,ite_eq_right (mem_erase.mp hj).1]
  rw [regular_quadratic,regular_quadratic,hs,h2]
  simp only [siteEnergy,gram,LinearMap.zero_apply,Pi.zero_apply]
  linarith only [mul_nonneg (add_nonneg hd ha) (sq_nonneg (x i))]

private lemma quad_positive (hd : 0 ≤ d) (hk : d + (n:ℝ)*a = K) (hK : 0 < K)
    {x : Fin n → ℝ} (hx : 0 ≤ x) (hne : x ≠ 0) : 0 < gramQuadratic 0 d a x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have hp : 0 < x i := lt_of_le_of_ne (hx i) (Ne.symm hi)
  have hs := hp.trans_le (single_le_sum (f := x) (fun j _ => hx j) (mem_univ i))
  have h := regular_signed' hd hk x
  rw [Fintype.card_fin] at h
  exact pos_of_mul_pos_right ((mul_pos hK (sq_pos_of_pos hs)).trans_le h) (by positivity)

lemma exitZSq_mul (hd : 0 ≤ d) (hk : d + (n:ℝ)*a = K) (hK : 0 < K)
    (i : Fin n) {x : Fin n → ℝ} (hx : 0 ≤ x) :
    gramQuadratic 0 d a x * exitZSq d a K i x = gramQuadratic 0 d a (deleteCoord i x) := by
  by_cases hz : x = 0
  · simp [hz,deleteCoord,gramQuadratic]
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hq := quad_positive hd hk hK hx hz
  rw [exitZSq,angularW,deleteCoord_smul,gramQuadratic_smul,div_pow,
    Real.sq_sqrt (mul_pos hn hK).le,Real.sq_sqrt hq.le]
  field_simp

lemma exitZSq_bounds (hd : 0 ≤ d) (ha : 0 ≤ a) (hk : d + (n:ℝ)*a = K) (hK : 0 < K)
    (i : Fin n) {x : Fin n → ℝ} (hx : 0 ≤ x) : exitZSq d a K i x ∈ Set.Icc (0:ℝ) 1 := by
  by_cases hz : x = 0
  · simp [hz,exitZSq,angularW,deleteCoord,gramQuadratic]
  have hq := quad_positive hd hk hK hx hz
  have he := exitZSq_mul hd hk hK i hx
  constructor
  · apply nonneg_of_mul_nonneg_right _ hq
    rw [he,regular_quadratic]
    exact add_nonneg (mul_nonneg hd (sum_nonneg fun _ _ => sq_nonneg _))
      (mul_nonneg ha (sq_nonneg _))
  apply le_of_mul_le_mul_left _ hq
  rw [he,mul_one]
  exact (deleted_quad hd ha i hx).1

lemma deleteCoord_measurable (i : Fin n) : Measurable (deleteCoord i) := by
  unfold deleteCoord
  fun_prop

lemma exitZSq_measurable (d a K : ℝ) (i : Fin n) : Measurable (exitZSq d a K i) := by
  have hw : Measurable (angularW (0 : Operator (Fin n)) d a K) :=
    (measurable_const.div (gramQuadratic_continuous 0 d a).sqrt.measurable).smul measurable_id
  exact ((gramQuadratic_continuous 0 d a).measurable.comp
    ((deleteCoord_measurable i).comp hw)).div_const _

lemma exitZSq_smul (d a K : ℝ) (i : Fin n) {r : ℝ} (hr : 0 < r) (w : Fin n → ℝ) :
    exitZSq d a K i (r • w) = exitZSq d a K i w := by
  rw [exitZSq,exitZSq,angularW_smul 0 d a K hr]

/-- Weighted fourth-power retention, without conditioning on the exit.
The estimate holds in every positive dimension. -/
theorem exit_retention (hd : 0 ≤ d) (ha : 0 ≤ a) (hk : d + (n:ℝ)*a = K)
    (hK : 0 < K) (i : Fin n) (hf : Measurable F) (hp : ∀ w, 0 ≤ F w)
    (hray : ∀ r : ℝ, 0 < r → ∀ w, F (r • w) = F w)
    (hdel : ∀ w, F (deleteCoord i w) = F w)
    (hi : Integrable (fun w => F w * density (gram 0 d a) K w) (orthant (Fin n))) :
    let τ := density (gram (0 : Operator (Fin n)) d a) K
    Integrable (fun w => (exitZSq d a K i w)^2*F w*τ w) (orthant (Fin n)) ∧
    (1-4/(n:ℝ))*(∫ w, F w*τ w ∂orthant (Fin n)) ≤
      ∫ w, (exitZSq d a K i w)^2*F w*τ w ∂orthant (Fin n) := by
  intro τ
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hm := regular_signed' hd hk
  have hl := density_law hm (gram_continuous _ _ _) hK (by simpa using hn) 0
  let G := fun w => exitZSq d a K i w ^ 2 * F w
  have hg : Measurable G := ((exitZSq_measurable d a K i).pow_const 2).mul hf
  have hg0 (w) : 0 ≤ G w := mul_nonneg (sq_nonneg _) (hp w)
  have hg' (r : ℝ) (hr : 0 < r) (w) : G (r • w) = G w := by
    unfold G
    rw [exitZSq_smul d a K i hr,hray r hr]
  have hgi : Integrable (fun w => G w * τ w) (orthant (Fin n)) := by
    refine hi.mono' (hg.mul hl.cont.measurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ici (a := (0 : Fin n → ℝ)))] with w hw
    have hb := exitZSq_bounds hd ha hk hK i hw
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hg0 w) (hl.pos w).le)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (hp w)
      (by nlinarith [hb.1,hb.2])) (hl.pos _).le
  refine ⟨hgi,?_⟩
  obtain ⟨h1,e1⟩ := orthant_radial_moment hm hn hK hf hp hray hi
  obtain ⟨h2,e2⟩ := orthant_site_moment hd ha hk hK i hf hp hray hdel hi
  obtain ⟨h3,e3⟩ := orthant_radial_moment hm hn hK hg hg0 hg' hgi
  have hs := h1.sub (h2.const_mul 4)
  have he : (∫ w, gramQuadratic 0 d a w * (F w*τ w) -
      4*((w i*gram 0 d a w i)*(F w*τ w)) ∂orthant (Fin n)) ≤
      ∫ w, gramQuadratic 0 d a w * (G w*τ w) ∂orthant (Fin n) := by
    apply integral_mono_ae hs h3
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ici (a := (0 : Fin n → ℝ)))] with w hw
    have hq := (site_bounds hd ha i hw).1.trans (site_bounds hd ha i hw).2
    have he := exitZSq_mul hd hk hK i hw
    have hb : gramQuadratic 0 d a w - 4 * siteEnergy d a i w ≤
        gramQuadratic 0 d a w * exitZSq d a K i w ^ 2 := by
      linarith only [(deleted_quad hd ha i hw).2,he,
        mul_nonneg hq (sq_nonneg (1-exitZSq d a K i w))]
    change gramQuadratic 0 d a w * (F w*τ w) - 4*(siteEnergy d a i w*(F w*τ w)) ≤
      gramQuadratic 0 d a w * (G w*τ w)
    unfold G
    linarith only [mul_le_mul_of_nonneg_right hb (mul_nonneg (hp w) (show 0 ≤ τ w from (hl.pos _).le))]
  unfold τ at he ⊢
  rw [integral_sub h1 (h2.const_mul 4),integral_const_mul,e1,e2,e3] at he
  apply le_of_mul_le_mul_left _ (mul_pos hn hK)
  apply le_trans _ he
  exact le_of_eq (by field_simp)

lemma deformationForm_continuous (D : Operator (Fin n)) : Continuous (deformationForm D) :=
  continuous_finsetSum univ fun j _ =>
    (continuous_apply j).mul ((continuous_apply j).comp D.continuous_of_finiteDimensional)

lemma exitH_measurable (D : Operator (Fin n)) (d a : ℝ) (i : Fin n) :
    Measurable (exitH D d a i) :=
  ((deformationForm_continuous D).measurable.div (gramQuadratic_continuous 0 d a).measurable).comp
    (deleteCoord_measurable i)

lemma exitH_delete (D : Operator (Fin n)) (d a : ℝ) (i : Fin n) (w : Fin n → ℝ) :
    exitH D d a i (deleteCoord i w) = exitH D d a i w := by
  have he : deleteCoord i (deleteCoord i w) = deleteCoord i w := by
    funext j; by_cases h : j = i <;> simp [deleteCoord_apply,h]
  rw [exitH,he,exitH]

lemma normalized_form (hd : 0 ≤ d) (hk : d + (n:ℝ)*a = K) (hK : 0 < K)
    (D : Operator (Fin n)) (i : Fin n) {w : Fin n → ℝ} (hw : 0 ≤ w) :
    deformationForm D (angularW 0 d a K (deleteCoord i w)) = n*K*exitH D d a i w := by
  by_cases hz : deleteCoord i w = 0
  · simp [hz,exitH,angularW,deformationForm]
  have hq := quad_positive hd hk hK (deleteCoord_nonneg i hw) hz
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  rw [angularW,deformationForm_smul,div_pow,sq_sqrt (mul_pos hn hK).le,sq_sqrt hq.le,exitH]
  ring

/-- Integrability is automatic: on the orthant, the deleted regular
direction stays in the radius-`n` ball, including on the coordinate axis. -/
lemma exitH_sq_integrable (hd : 0 ≤ d) (hk : d + (n:ℝ)*a = K) (hK : 0 < K)
    (D : Operator (Fin n)) (i : Fin n) :
    Integrable (fun w => exitH D d a i w ^ 2 * density (gram 0 d a) K w) (orthant (Fin n)) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hm := regular_signed' hd hk
  have hl := density_law hm (gram_continuous _ _ _) hK (by simpa using hn) 0
  have hg : Continuous (fun v => (deformationForm D v / (n*K))^2) :=
    ((deformationForm_continuous D).div_const _).pow 2
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Fin n → ℝ) (n : ℝ)).bddAbove_image hg.continuousOn
  refine (hl.finite.const_mul C).mono'
    (((exitH_measurable D d a i).pow_const 2).mul hl.cont.measurable).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ici (a := (0 : Fin n → ℝ)))] with w hw
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (hl.pos w).le)]
  apply mul_le_mul_of_nonneg_right _ (hl.pos w).le
  refine hC ⟨angularW 0 d a K (deleteCoord i w),Metric.mem_closedBall.mpr ?_,?_⟩
  · rw [dist_zero_right]
    exact angularW_norm_le hm hn hK (deleteCoord_nonneg i hw)
  dsimp only
  rw [normalized_form hd hk hK D i hw,mul_div_cancel_left₀ _ (mul_pos hn hK).ne']

theorem exitH_retention (hd : 0 ≤ d) (ha : 0 ≤ a) (hk : d + (n:ℝ)*a = K)
    (hK : 0 < K) (D : Operator (Fin n)) (i : Fin n) :
    let τ := density (gram (0 : Operator (Fin n)) d a) K
    Integrable (fun w => exitZSq d a K i w ^ 2 * exitH D d a i w ^ 2 * τ w) (orthant (Fin n)) ∧
    (1-4/(n:ℝ))*(∫ w, exitH D d a i w ^ 2 * τ w ∂orthant (Fin n)) ≤
      ∫ w, exitZSq d a K i w ^ 2 * exitH D d a i w ^ 2 * τ w ∂orthant (Fin n) := by
  refine exit_retention hd ha hk hK i (F := fun w => exitH D d a i w ^ 2)
    ((exitH_measurable D d a i).pow_const 2) (fun _ => sq_nonneg _) ?_ ?_
    (exitH_sq_integrable hd hk hK D i)
  · intro r hr w
    rw [exitH_smul D d a i w hr.ne']
  intro w
  rw [exitH_delete]

end SphericalCovering.AngularLoss
