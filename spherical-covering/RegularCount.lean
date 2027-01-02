module

public import OrthantPrice
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

noncomputable section
namespace SphericalCovering
namespace RegularCount
open MeasureTheory Real Set Filter
open scoped Topology Classical

/-! Count comparison of Aquila. We keep the normal integrals unnormalized.
Instead of a beta comparison, integrate the derivative of
`bell (α-1) z * F z ^ n * F (-z)`. The remainder is an odd signed factor
multiplied by a strictly increasing power of the normal distribution function. -/

private def bell (p z : ℝ) := exp (-(p/2)*z^2)
private def Z (p : ℝ) := ∫ z, bell p z
private def F (z : ℝ) := ∫ x in Ioi (-z), bell 1 x
private def M (p : ℝ) (n : ℕ) := ∫ z, bell p z * F z ^ n

variable {p z : ℝ} {m n : ℕ}

private lemma bell_pos (p z : ℝ) : 0 < bell p z := exp_pos _
private lemma bell_neg (p z : ℝ) : bell p (-z) = bell p z := by simp [bell]
private lemma bell_int (hp : 0 < p) : Integrable (bell p) := integrable_exp_neg_mul_sq (half_pos hp)
private lemma bell_deriv (p z : ℝ) : HasDerivAt (bell p) (-p*z*bell p z) z := by
  refine (((hasDerivAt_id' z).pow 2).const_mul (-(p/2))).exp.congr_deriv ?_
  unfold bell
  simp only [Pi.pow_apply]
  ring

private lemma bell_cont (p : ℝ) : Continuous (bell p) := by unfold bell; fun_prop

private lemma Z_pos (hp : 0 < p) : 0 < Z p := by
  apply (integral_pos_iff_support_of_nonneg (fun x => (bell_pos p x).le) (bell_int hp)).mpr
  rw [show Function.support (bell p) = univ from Set.eq_univ_of_forall fun _ => (bell_pos _ _).ne']
  exact isOpen_univ.measure_pos volume Set.univ_nonempty

private lemma F_pos (z : ℝ) : 0 < F z := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae (f := bell 1)
    (Eventually.of_forall fun _ => (bell_pos _ _).le) (bell_int zero_lt_one).integrableOn).mpr
  rw [show Function.support (bell 1) = univ from Set.eq_univ_of_forall fun _ => (bell_pos _ _).ne',
    univ_inter]
  exact isOpen_Ioi.measure_pos volume ⟨-z+1,by simp⟩

private lemma F_sum (z : ℝ) : F z + F (-z) = Z 1 := by
  rw [F,F,neg_neg]
  have h := integral_comp_neg_Ioi (-z) (bell 1)
  simp only [bell_neg,neg_neg] at h
  rw [h,← compl_Iic,integral_add_compl measurableSet_Iic (bell_int zero_lt_one)]
  rfl

private lemma F_le (z : ℝ) : F z ≤ Z 1 := by linarith only [F_sum z,F_pos (-z)]

private lemma F_deriv (z : ℝ) : HasDerivAt F (bell 1 z) z := by
  let tail := fun z => ∫ x in Ioi z, bell 1 x
  have h : HasDerivAt tail (-bell 1 (-z)) (-z) := by
    have he : tail = fun t => (∫ x in t..(-z), bell 1 x) + tail (-z) := by
      funext t
      rw [← sub_eq_iff_eq_add]
      exact intervalIntegral.integral_Ioi_sub_Ioi' (bell_int zero_lt_one).integrableOn
        (bell_int zero_lt_one).integrableOn
    rw [he]
    exact (intervalIntegral.integral_hasDerivAt_left ((bell_cont 1).intervalIntegrable _ _)
      ((bell_cont 1).stronglyMeasurableAtFilter _ _) (bell_cont 1).continuousAt).add_const _
  exact (h.comp z (hasDerivAt_id' z).neg).congr_deriv (by simp [bell_neg])

private lemma F_cont : Continuous F := continuous_iff_continuousAt.mpr fun z => (F_deriv z).continuousAt

private lemma F_mono : StrictMono F := by
  apply strictMono_of_deriv_pos
  intro z
  rw [(F_deriv z).deriv]
  exact bell_pos _ _

private lemma F_reflect (z : ℝ) : HasDerivAt (fun x => F (-x)) (-bell 1 z) z := by
  exact ((F_deriv (-z)).comp z (hasDerivAt_id' z).neg).congr_deriv (by simp [bell_neg])

private def D (z : ℝ) := bell 1 z * (F z - F (-z)) - z * F z * F (-z)

private lemma D_deriv (z : ℝ) : HasDerivAt D (2 * bell 1 z ^ 2 - F z * F (-z)) z := by
  refine (((bell_deriv 1 z).mul ((F_deriv z).sub (F_reflect z))).sub
    (((hasDerivAt_id' z).mul (F_deriv z)).mul (F_reflect z))).congr_deriv ?_
  simp only [Pi.sub_apply, Pi.mul_apply]
  ring

private lemma gap (hz : 0 < z) : 2*z*bell 1 z < F z - F (-z) := by
  let A := fun u : ℝ => F u - F (-u) - 2*u*bell 1 u
  have h (u) : HasDerivAt A (2*u^2*bell 1 u) u := by
    refine (((F_deriv u).sub (F_reflect u)).sub
      (((hasDerivAt_id' u).const_mul 2).mul (bell_deriv 1 u))).congr_deriv ?_
    ring
  have hm : StrictMonoOn A (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
      (continuous_iff_continuousAt.mpr (fun u => (h u).continuousAt)).continuousOn
    rw [interior_Ici]
    intro u hu
    rw [(h u).deriv]
    exact mul_pos (mul_pos two_pos (sq_pos_of_pos hu)) (bell_pos _ _)
  have he := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hz.le) hz
  simpa [A,sub_pos] using he

/-- Dividing the usual normal hazard remainder by `z` avoids any estimate
of its turning point. Its derivative has the sign of the rectangle error. -/
private lemma D_pos (hz : 0 < z) : 0 < D z := by
  let A := fun z : ℝ => D z / z
  have h (u : ℝ) (hu : 0 < u) : HasDerivAt A
      (bell 1 u * (2*u*bell 1 u - (F u - F (-u))) / u^2) u := by
    refine ((D_deriv u).fun_div (hasDerivAt_id' u) hu.ne').congr_deriv ?_
    unfold D
    ring
  have hm : StrictAntiOn A (Ioi 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
      (fun u hu => (h u hu).continuousAt.continuousWithinAt)
    rw [isOpen_Ioi.interior_eq]
    intro u hu
    rw [(h u hu).deriv]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (bell_pos _ _) (sub_neg.mpr (gap hu)))
      (sq_pos_of_pos hu)
  have hn : Tendsto (fun x => F (-x)) atTop (𝓝 0) := by
    simp only [F,neg_neg]
    exact tendsto_integral_Ioi_zero tendsto_id
  have hp : Tendsto F atTop (𝓝 (Z 1)) := by
    have he : F = fun x => Z 1 - F (-x) := funext fun x => eq_sub_of_add_eq (F_sum x)
    rw [he]
    simpa only [sub_zero] using hn.const_sub (Z 1)
  have hb : Tendsto (fun x => bell 1 x / x) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ tendsto_inv_atTop_zero
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
      exact (div_pos (bell_pos _ _) hx).le
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
      rw [← one_div]
      exact div_le_div_of_nonneg_right (exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])) hx.le
  have ha : Tendsto A atTop (𝓝 0) := by
    have he := (hb.mul (hp.sub hn)).sub (hp.mul hn)
    simp only [zero_mul,mul_zero,sub_zero] at he
    refine he.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    unfold A D
    field_simp
  have h₁ : 0 ≤ A (z+1) := by
    apply le_of_tendsto ha
    filter_upwards [eventually_ge_atTop (z+1)] with x hx
    exact hm.antitoneOn (show z+1 ∈ Ioi (0:ℝ) from by simp; linarith)
      (show x ∈ Ioi (0:ℝ) from by simp; linarith) hx
  have h₂ : 0 < A z := h₁.trans_lt (hm hz (by simp;linarith) (by linarith))
  simpa only [zero_mul] using (lt_div_iff₀ hz).mp h₂

private lemma F_pow_int {g : ℝ → ℝ} (hi : Integrable g) (n : ℕ) :
    Integrable (fun z => g z * F z ^ n) := by
  refine hi.mul_bdd (g := fun z => F z ^ n) (c := Z 1 ^ n)
    (F_cont.pow n).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (F_pos z).le _)]
  exact pow_le_pow_left₀ (F_pos z).le (F_le z) n

private lemma F_neg_int {g : ℝ → ℝ} (hi : Integrable g) :
    Integrable (fun z => g z * F (-z)) := by
  refine hi.mul_bdd (g := fun z => F (-z)) (c := Z 1)
    (F_cont.comp continuous_neg).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (F_pos _).le]
  exact F_le _

private lemma M_pos (hp : 0 < p) (n : ℕ) : 0 < M p n := by
  have h (z : ℝ) : 0 < bell p z * F z ^ n := mul_pos (bell_pos _ _) (pow_pos (F_pos z) _)
  apply (integral_pos_iff_support_of_nonneg (fun x => (h x).le) (F_pow_int (bell_int hp) n)).mpr
  rw [show Function.support (fun z => bell p z * F z ^ n) = univ from
    Set.eq_univ_of_forall fun x => (h x).ne']
  exact isOpen_univ.measure_pos volume Set.univ_nonempty

private lemma paired_positive {g : ℝ → ℝ} (hi : Integrable g)
    (hp : ∀ x, 0 < x → 0 < g x + g (-x)) : 0 < ∫ x, g x := by
  have hj : IntegrableOn (fun x => g (-x)) (Ioi (0 : ℝ)) :=
    hi.comp_neg.integrableOn
  have he : (∫ x in Ioi (0 : ℝ), g x + g (-x)) = ∫ x, g x := by
    rw [integral_add hi.integrableOn hj,integral_comp_neg_Ioi,neg_zero,add_comm,
      ← compl_Iic,integral_add_compl measurableSet_Iic hi]
  rw [← he]
  apply (setIntegral_pos_iff_support_of_nonneg_ae (f := fun x => g x + g (-x)) ?_
    (hi.integrableOn.add hj)).mpr
  · apply (isOpen_Ioi.measure_pos volume ⟨(1 : ℝ),zero_lt_one⟩).trans_le
    exact measure_mono fun x hx => ⟨(hp x hx).ne',hx⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (hp x hx).le

private theorem moment_ratio (hp : 1 < p) (hn : 0 < n) :
    (p+n)*Z 1*M p n < (2*p+n)*M p (n+1) := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hp' := sub_pos.mpr hp
  let A := fun z => bell p z * F z ^ n
  let B := fun z => bell p z * F z ^ (n+1)
  let T := fun z => z * bell (p-1) z * F z ^ (n+1) * F (-z)
  let P := fun z => bell (p-1) z * F z ^ (n+1) * F (-z)
  let J := fun z => (1-p)*T z + ((n:ℝ)+1)*Z 1*A z - ((n:ℝ)+2)*B z
  have hA : Integrable A := F_pow_int (bell_int hp₀) _
  have hB : Integrable B := F_pow_int (bell_int hp₀) _
  have hT : Integrable T :=
    F_neg_int (F_pow_int (integrable_mul_exp_neg_mul_sq (half_pos hp')) _)
  have hP : Integrable P := F_neg_int (F_pow_int (bell_int hp') _)
  have hJ : Integrable J := ((hT.const_mul _).add (hA.const_mul _)).sub (hB.const_mul _)
  have hb (z) : bell p z = bell (p-1) z * bell 1 z := by
    rw [bell,bell,bell,← exp_add]
    congr 1
    ring
  have hd (z) : HasDerivAt P (J z) z := by
    refine (((bell_deriv (p-1) z).mul ((F_deriv z).pow (n+1))).mul
      (F_reflect z)).congr_deriv ?_
    simp only [J,A,B,T,Pi.pow_apply,Pi.mul_apply,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,
      pow_succ,hb,← F_sum z]
    ring
  have hj := integral_eq_zero_of_hasDerivAt_of_integrable hd hJ hP
  let U := fun z => (2*p+n)*B z - (p+n)*Z 1*A z + J z
  have hU : Integrable U := ((hB.const_mul _).sub (hA.const_mul _)).add hJ
  have he (z) : U z = (p-1)*bell (p-1) z * F z ^ n * D z := by
    simp only [U,J,A,B,T,D,pow_succ,hb,← F_sum z]
    ring
  have hc : 0 < ∫ z, U z := by
    apply paired_positive hU
    intro z hz
    have hD : D (-z) = -D z := by rw [D,D,neg_neg,bell_neg]; ring
    rw [he,he,hD,bell_neg]
    have hF := pow_lt_pow_left₀ (F_mono (neg_lt_self hz)) (F_pos (-z)).le hn.ne'
    linarith only [mul_pos (mul_pos (mul_pos hp' (bell_pos (p-1) z)) (sub_pos.mpr hF)) (D_pos hz)]
  unfold U at hc
  rw [integral_add ((hB.const_mul _).sub' (hA.const_mul _)) hJ,
    integral_sub (hB.const_mul _) (hA.const_mul _), integral_const_mul,integral_const_mul,
    hj,add_zero,sub_pos] at hc
  exact hc

variable {K r : ℝ}
private abbrev Vec (n : ℕ) := Fin n → ℝ
private def joint (p r z : ℝ) (x : Vec n) :=
  bell p z * ∏ i, bell 1 (r * x i - z)

private lemma positive_factor (hr : 0 < r) (z : ℝ) :
    (∫ x in Ioi (0 : ℝ), bell 1 (r*x-z)) = r⁻¹ * F z := by
  rw [integral_comp_mul_left_Ioi (fun y => bell 1 (y-z)) 0 hr,mul_zero,smul_eq_mul,F,
    ← integral_indicator measurableSet_Ioi,← integral_indicator measurableSet_Ioi,
    ← integral_sub_right_eq_self ((Ioi (-z)).indicator (bell 1)) z]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  simp only [Set.indicator,mem_Ioi]
  simp only [show -z < x-z ↔ 0 < x by constructor <;> intro h <;> linarith]

private lemma free_factor (hr : 0 < r) (z : ℝ) :
    (∫ x, bell 1 (r*x-z)) = r⁻¹ * Z 1 := by
  rw [Measure.integral_comp_mul_left (fun y => bell 1 (y-z)) r,abs_of_pos (inv_pos.mpr hr),
    smul_eq_mul,integral_sub_right_eq_self]
  rfl

private lemma joint_positive (hr : 0 < r) (p z : ℝ) :
    (∫ x in positiveCone n, joint p r z x) = r⁻¹ ^ n * (bell p z * F z ^ n) := by
  have hs : positiveCone n = Set.univ.pi (fun _ : Fin n => Ioi (0:ℝ)) := by
    ext x; simp [positiveCone,Set.mem_pi]
  unfold joint
  rw [integral_const_mul,hs,volume_pi,Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (fun (_ : Fin n) x => bell 1 (r*x-z))]
  simp only [positive_factor hr,Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_pow]
  ring

private lemma joint_free (hr : 0 < r) (p z : ℝ) (i : Fin (n+1)) :
    (∫ x in freedCone i, joint p r z x) = (r⁻¹ ^ (n+1)*Z 1) * (bell p z * F z ^ n) := by
  let s : Fin (n+1) → Set ℝ := fun j => if j = i then univ else Ioi 0
  have hs : freedCone i = Set.univ.pi s := by
    ext x
    rw [Set.mem_pi]
    constructor
    · intro h j _
      by_cases he : j = i
      · simp [s,he]
      simp only [s,ite_eq_right he]
      exact h j he
    · intro h j hj
      simpa only [s,ite_eq_right hj,mem_Ioi] using h j (mem_univ j)
  unfold joint
  rw [integral_const_mul,hs,volume_pi,Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (fun (_ : Fin (n+1)) x => bell 1 (r*x-z)),
    Fin.prod_univ_succAbove _ i]
  simp only [ite_true,ite_eq_right (Fin.succAbove_ne _ _),Measure.restrict_univ,
    positive_factor hr,free_factor hr,Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_pow,
    pow_succ]
  ring

/-- A common normal coordinate converts the regular quadratic density to
a product. Integrating it out reconstructs the original density and its
normalizer, with the same factors on all the cones. -/
private lemma joint_split (hp : 0 < p)
    (hr : r^2 = 1 - (K-1)/((n:ℝ)-1))
    (ha : (K-1)/((n:ℝ)-1) = -(r^2/(p+n))) (z : ℝ) (x : Vec n) :
    joint p r z x = density (regularForm n K) x *
      bell (p+n) (z - r*(∑ i, x i)/(p+n)) := by
  have h : 0 < p+n := by positivity
  have he : (∑ i, (r*x i-z)^2) =
      r^2*(∑ i, x i^2) - 2*r*z*(∑ i, x i) + n*z^2 := by
    simp only [sub_sq,mul_pow,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum,← Finset.sum_mul]
    ring
  have hQ : regularForm n K x = r^2*(∑ i, x i^2) - r^2/(p+n)*(∑ i, x i)^2 := by
    dsimp only [regularForm]
    rw [← hr,ha,neg_mul,sub_eq_add_neg]
  simp only [joint,density,bell,← exp_sum,← Finset.mul_sum,he,hQ,← exp_add]
  congr 1
  field_simp
  ring

private lemma joint_cone (hi : Integrable (density (regularForm n K))) (hp : 0 < p)
    (hr : r^2 = 1 - (K-1)/((n:ℝ)-1))
    (ha : (K-1)/((n:ℝ)-1) = -(r^2/(p+n))) (s : Set (Vec n)) :
    (∫ z, ∫ x in s, joint p r z x) = (∫ x in s, density (regularForm n K) x)*Z (p+n) := by
  have h : 0 < p+n := by positivity
  have ht (x : Vec n) : (∫ z, joint p r z x) = density (regularForm n K) x * Z (p+n) := by
    simp only [joint_split hp hr ha,integral_const_mul,integral_sub_right_eq_self,Z]
  have hm : Continuous (Function.uncurry (joint (n := n) p r)) := by
    unfold Function.uncurry joint bell
    fun_prop
  have hj : Integrable (Function.uncurry (joint p r)) (volume.prod (volume.restrict s)) := by
    apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
    constructor
    · filter_upwards with x
      by_contra hne
      have he := integral_undef hne
      change (∫ z, joint p r z x) = 0 at he
      rw [ht] at he
      exact (mul_pos (exp_pos _) (Z_pos h)).ne' he
    · refine (hi.integrableOn.mul_const (Z (p+n))).congr (Eventually.of_forall fun x => ?_)
      have hpos (z) : 0 < joint p r z x :=
        mul_pos (bell_pos _ _) (Finset.prod_pos fun _ _ => bell_pos _ _)
      simp only [Function.uncurry_apply_pair,Real.norm_of_nonneg (hpos _).le,ht]
  rw [integral_integral_swap hj]
  simp only [ht,integral_mul_const]

private theorem formula (hn : 0 < n) (hk : 0 < K) (hkn : K < (n+1:ℕ))
    (hp : 0 < p) (hr : 0 < r)
    (hr' : r^2 = 1 - (K-1)/(((n+1:ℕ):ℝ)-1))
    (ha : (K-1)/(((n+1:ℕ):ℝ)-1) = -(r^2/(p+(n+1:ℕ)))) :
    regularPrice (n+1) K = (n+1:ℕ) * Z 1 * M p n / M p (n+1) := by
  have hi := regular_integrable (show 1 < n+1 by omega) hk hkn
  have hc := joint_cone hi hp hr' ha
  let N := Z (p+(n+1:ℕ))
  have hN : 0 < N := Z_pos (by positivity)
  have h₀ : (∫ x in positiveCone (n+1), density (regularForm (n+1) K) x) * N =
      r⁻¹ ^ (n+1) * M p (n+1) := by
    simpa only [N,M,joint_positive hr,integral_const_mul] using (hc (positiveCone (n+1))).symm
  have h₁ (i : Fin (n+1)) : (∫ x in freedCone i, density (regularForm (n+1) K) x) * N =
      (r⁻¹ ^ (n+1) * Z 1) * M p n := by
    simpa only [N,M,joint_free hr,integral_const_mul] using (hc (freedCone i)).symm
  rw [regularPrice,← freed_price hi,← mul_div_mul_right _ _ hN.ne',h₀,Finset.sum_mul]
  simp only [h₁,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hM := M_pos hp (n+1)
  field_simp

private theorem count (hn : 0 < n) (hk : 1/((n+1:ℕ):ℝ) < K) (hk' : K < 1) :
    regularPrice (n+1) K < (n+1:ℕ) + (n+1:ℕ)*K := by
  let p := K*n/(1-K)
  let r := √(1 - (K-1)/(((n+1:ℕ):ℝ)-1))
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hN : 1 < ((n+1:ℕ):ℝ) := by push_cast; linarith
  have hK : 0 < K := (by positivity : 0 < 1/((n+1:ℕ):ℝ)).trans hk
  have hd := sub_pos.mpr hk'
  have hp : 1 < p := by
    rw [div_lt_iff₀ (by positivity)] at hk
    unfold p
    rw [lt_div_iff₀ hd]
    push_cast at hk
    linarith
  have hp' := zero_lt_one.trans hp
  have ha : (K-1)/(((n+1:ℕ):ℝ)-1) < 0 :=
    div_neg_of_neg_of_pos (sub_neg.mpr hk') (sub_pos.mpr hN)
  have hr₀ := sub_pos.mpr (ha.trans zero_lt_one)
  have hr : 0 < r := sqrt_pos.mpr hr₀
  have hr' : r^2 = _ := sq_sqrt hr₀.le
  have he : (K-1)/(((n+1:ℕ):ℝ)-1) = -(r^2/(p+(n+1:ℕ))) := by
    have hh : 0 < p+(n+1:ℕ) := by positivity
    rw [hr',eq_neg_iff_add_eq_zero,← mul_eq_zero_iff_left hh.ne',mul_add,mul_div_cancel₀ _ hh.ne']
    unfold p
    push_cast
    rw [add_sub_cancel_right]
    field_simp
    ring
  rw [formula hn hK (hk'.trans hN) hp' hr hr' he,div_lt_iff₀ (M_pos hp' _)]
  have h : 2*p + n = (1+K)*(p+n) := by unfold p; field_simp; ring
  have hm := moment_ratio hp hn
  rw [h] at hm
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ p+n by positivity)
  linarith only [mul_lt_mul_of_pos_left hm (zero_lt_one.trans hN)]

end RegularCount

/-- Aquila's count comparison, in the price parameter `K = n cos² r`.
The proof in fact applies in every dimension `n ≥ 2`. -/
theorem regularPrice_count {n : ℕ} (hn : 2 ≤ n) (K : ℝ) (hk : 1 / (n:ℝ) < K) (hk' : K < 1) :
    regularPrice n K < n + n*K := by
  cases n with
  | zero => omega
  | succ n => exact RegularCount.count (by omega) hk hk'

end SphericalCovering
