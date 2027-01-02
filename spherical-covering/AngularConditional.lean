module

public import AngularRatio
public import AngularMean
public import AngularExit

/-!
# Angular disintegration on deleted directions

Use a positive coordinate `j ≠ i` as radius. Integrating it out first
leaves a one-dimensional power kernel in coordinate `i`. Both the paid
and freed cones then have the same transverse Jacobian. This directly
compares affine tests of the angular centroid with the actual ray price.
-/

@[expose] public section

namespace SphericalCovering.AngularLoss

open MeasureTheory Finset Module
open scoped Classical

noncomputable section

variable {n m : ℕ} {D : Operator (Fin n)} {d a K : ℝ}

local notation "gauss" => SphericalCovering.density

/-- Coordinate insertion, with the inherited ordering on the other coordinates. -/
def insertAt (i : Fin (m+1)) (t : ℝ) (z : Fin m → ℝ) : Fin (m+1) → ℝ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm (t,z)

@[simp] theorem insertAt_self (i : Fin (m+1)) (t : ℝ) (z : Fin m → ℝ) :
    insertAt i t z i = t := by
  simp [insertAt, MeasurableEquiv.piFinSuccAbove_symm_apply]

@[simp] theorem insertAt_other (i : Fin (m+1)) (t : ℝ) (z : Fin m → ℝ) (j : Fin m) :
    insertAt i t z (i.succAbove j) = z j := by
  simp [insertAt, MeasurableEquiv.piFinSuccAbove_symm_apply]

private theorem insertAt_scale (i : Fin (m+1)) (t : ℝ) (z : Fin m → ℝ) :
    insertAt i t (t • z) = t • insertAt i 1 z := by
  funext j
  by_cases hj : j = i
  · simp [hj]
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
  simp

private theorem slice_integral (i : Fin (m+1)) {f : (Fin (m+1) → ℝ) → ℝ}
    (hi : Integrable f) :
    Integrable (fun z => ∫ t, f (insertAt i t z)) ∧
    (∫ x, f x) = ∫ z, ∫ t, f (insertAt i t z) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm
  have hp : MeasurePreserving e ((volume : Measure ℝ).prod volume) volume := by
    rw [← Measure.volume_eq_prod]
    exact (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm
  have hc := (hp.integrable_comp hi.aestronglyMeasurable).mpr hi
  exact ⟨hc.integral_prod_right, (hp.integral_comp' f).symm.trans (integral_prod_symm _ hc)⟩

/-- In the chart `r = x j > 0`, the remaining `m` coordinates contribute
the Jacobian `r^m`. The integrability statement permits a second slicing. -/
private theorem projective_integral (j : Fin (m+1)) {f : (Fin (m+1) → ℝ) → ℝ}
    (hm : Measurable f) (hi : Integrable f) (hz : ∀ x, x j ≤ 0 → f x = 0) :
    let g := fun z => ∫ r in Set.Ioi (0 : ℝ), r^m * f (r • insertAt j 1 z)
    Integrable g ∧ (∫ x, f x) = ∫ z, g z := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j).symm
  have hp : MeasurePreserving e ((volume : Measure ℝ).prod volume) volume := by
    rw [← Measure.volume_eq_prod]
    exact (volume_preserving_piFinSuccAbove (fun _ => ℝ) j).symm
  let ν := (volume : Measure ℝ).restrict (Set.Ioi 0)
  let h := fun p : ℝ × (Fin m → ℝ) => p.1 ^ m * f (p.1 • insertAt j 1 p.2)
  have hc := (hp.integrable_comp hi.aestronglyMeasurable).mpr hi
  have hν : Integrable (f ∘ e) (ν.prod volume) := by
    unfold ν
    rw [← Measure.restrict_univ (μ := (volume : Measure (Fin m → ℝ))), Measure.prod_restrict]
    exact hc.restrict
  have hscale (r : ℝ) (hr : 0 < r) (u : (Fin m → ℝ) → ℝ) :
      (∫ z, r ^ m * u (r • z)) = ∫ z, u z := by
    rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume u r (hR := hr.le),
      Module.finrank_pi, Fintype.card_fin, smul_eq_mul, mul_inv_cancel_left₀ (pow_ne_zero _ hr.ne')]
  have he (r : ℝ) (z) : h (r,z) = r^m * (f ∘ e) (r,r • z) := by
    unfold h
    rw [← insertAt_scale]
    rfl
  have hmeas : Measurable h := by
    have hev : Measurable (fun z => insertAt j 1 z) :=
      e.measurable.comp (measurable_const.prodMk measurable_id)
    exact (measurable_fst.pow_const _).mul (hm.comp
      (measurable_fst.smul (hev.comp measurable_snd)))
  have hhi : Integrable h (ν.prod volume) := by
    apply (integrable_prod_iff hmeas.aestronglyMeasurable).mpr
    obtain ⟨h₁, h₂⟩ := (integrable_prod_iff hν.aestronglyMeasurable).mp hν
    constructor
    · filter_upwards [h₁, ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hir hr
      simp only [he]
      exact (hir.comp_smul (ne_of_gt hr)).const_mul _
    · refine h₂.congr ?_
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))]
        with r hr
      have hr' : 0 < r := hr
      simp only [he, norm_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr'.le m)]
      exact (hscale r hr' (fun z => |(f ∘ e) (r,z)|)).symm
  refine ⟨hhi.integral_prod_right, ?_⟩
  have eq : (∫ x, f x) = ∫ p, (f ∘ e) p ∂ν.prod volume := by
    rw [← hp.integral_comp' f]
    unfold ν
    conv_rhs =>
      rw [← Measure.restrict_univ (μ := (volume : Measure (Fin m → ℝ))), Measure.prod_restrict]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero (f := f ∘ e)
    intro p hnp
    apply hz
    change insertAt j p.1 p.2 j ≤ 0
    simpa using hnp
  refine eq.trans ((integral_prod _ hν).trans (Eq.trans ?_ (integral_prod_symm h hhi)))
  rw [integral_prod _ hhi]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with r hr
  simp only [he]
  exact (hscale r hr (fun z => (f ∘ e) (r,z))).symm

theorem projective_gaussian (hn : 1 < m+1) (j : Fin (m+1))
    {Q H : (Fin (m+1) → ℝ) → ℝ} (hc : Continuous Q)
    (hq : ∀ x ≠ 0, 0 < Q x) (hq' : ∀ (r : ℝ) x, Q (r • x) = r^2 * Q x)
    (hm : Measurable H) (hr : ∀ (r : ℝ), 0 < r → ∀ x, H (r • x) = H x)
    (hi : Integrable (fun x => H x * gauss Q x)) (hz : ∀ x, x j ≤ 0 → H x = 0) :
    let g := fun z => H (insertAt j 1 z) *
      (radialConstant (m+1) * Q (insertAt j 1 z) ^ (-((m+1 : ℕ) : ℝ)/2))
    Integrable g ∧ (∫ x, H x * gauss Q x) = ∫ z, g z := by
  have hg : Continuous (gauss Q) := by unfold SphericalCovering.density; fun_prop
  have h := projective_integral j (f := fun x => H x * gauss Q x) (hm.mul hg.measurable) hi
    (fun x hx => by rw [hz x hx, zero_mul])
  have he (z : Fin m → ℝ) :
      (∫ r in Set.Ioi (0 : ℝ), r^m * (H (r • insertAt j 1 z) * gauss Q (r • insertAt j 1 z))) =
      H (insertAt j 1 z) *
        (radialConstant (m+1) * Q (insertAt j 1 z) ^ (-((m+1 : ℕ) : ℝ)/2)) := by
    have hp := hq (insertAt j 1 z) (fun hzero => by simpa using congrFun hzero j)
    rw [← radialGaussian_integral hn hp, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr' => ?_
    rw [hr r hr', SphericalCovering.density, hq', Nat.add_sub_cancel]
    ring
  simpa only [he] using h

/-- Transverse scale for `wᵢ = ρ √K y`, written in terms of the unnormalized
deleted vector. -/
def rayScale (D : Operator (Fin n)) (d a K : ℝ) (v : Fin n → ℝ) : ℝ :=
  (Real.sqrt (gramQuadratic D d a v) / Real.sqrt (n*K)) * Real.sqrt K

private theorem rayScale_facts (i : Fin n) (hK : 0 < K)
    {v : Fin n → ℝ} (hv : v i = 0) (hq : 0 < gramQuadratic D d a v) :
    let b := rayScale D d a K v
    0 < b ∧ b^2 = gramQuadratic D d a v / n ∧
      gram D d a v i = b * exitX D d a K i v := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hd : deleteCoord i v = v := by simp [deleteCoord, hv]
  have hg (r : ℝ) : gram D d a (r • v) i = r * gram D d a v i := by
    simp only [gram, map_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    ring
  unfold rayScale
  refine ⟨by positivity, ?_, ?_⟩
  · rw [mul_pow, div_pow, Real.sq_sqrt hq.le, Real.sq_sqrt (mul_pos hn hK).le,
      Real.sq_sqrt hK.le]
    field_simp
  · rw [exitX, hd, angularW, hg]
    field_simp

private theorem gram_update (hz : ZeroDiagonal D) (hda : d+a = 1)
    (i : Fin n) {v : Fin n → ℝ} (hv : v i = 0) (t : ℝ) :
    gram D d a (Function.update v i t) i = gram D d a v i + t := by
  have he : Function.update v i t = v + t • Pi.single i 1 := by
    funext j
    by_cases hj : j = i <;> simp [hj, hv]
  rw [he]
  simp only [gram, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    sum_add_distrib, hz i, ← Finset.mul_sum]
  simp [Pi.single_apply]
  linarith only [congrArg (fun u => u*t) hda]

private theorem quadratic_update (hs : SymmetricDeformation D) (hz : ZeroDiagonal D)
    (hda : d+a = 1) (i : Fin n) {v : Fin n → ℝ} (hv : v i = 0) (t : ℝ) :
    gramQuadratic D d a (Function.update v i t) =
      gramQuadratic D d a v + 2*t*gram D d a v i + t^2 := by
  let e : Fin n → ℝ := t • Pi.single i 1
  have he : Function.update v i t = v + e := by
    funext j
    by_cases hj : j = i <;> simp [hj, hv, e]
  have hp (u : Fin n → ℝ) : (∑ j, e j * u j) = t * u i := by
    simp [e, Pi.single_apply, mul_ite, ite_mul]
  have h1 : D e i = 0 := by simp [e, hz i]
  have h2 : (∑ j, e j) = t := by simp [e, Pi.single_apply]
  have h3 : (∑ j, v j * e j) = t * v i := by
    rw [← hp v]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [he, gramQuadratic_split, gramQuadratic_split]
  simp only [deformationForm, map_add, Pi.add_apply, add_mul, mul_add, sq, sum_add_distrib]
  rw [hs v e, hp, hp, hp, hp e, h3, h1, h2]
  simp only [e, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, gram, hv]
  linarith only [congrArg (fun u => u*t^2) hda]

private theorem ray_quadratic (hs : SymmetricDeformation D) (hz : ZeroDiagonal D)
    (hda : d+a = 1) (hK : 0 < K) (i : Fin n)
    {v : Fin n → ℝ} (hv : v i = 0) (hq : 0 < gramQuadratic D d a v) (y : ℝ) :
    gramQuadratic D d a (Function.update v i (rayScale D d a K v * y)) =
      gramQuadratic D d a v * (1 + (2*exitX D d a K i v*y + y^2) / n) := by
  obtain ⟨_, hb, hx⟩ := rayScale_facts i hK hv hq
  rw [quadratic_update hs hz hda i hv, hx, mul_add, mul_one,
    ← mul_div_assoc, mul_comm _ (2*exitX D d a K i v*y + y^2), mul_div_assoc, ← hb]
  ring

/-- Jacobian and radial integral on a single deleted vector. -/
def rayJacobian (D : Operator (Fin n)) (d a K : ℝ) (v : Fin n → ℝ) :=
  rayScale D d a K v * radialConstant n * gramQuadratic D d a v ^ (-(n : ℝ)/2)

private theorem ray_slice (hs : SymmetricDeformation D) (hz : ZeroDiagonal D)
    (hda : d+a = 1) (hK : 0 < K) (hpd : ∀ x ≠ 0, 0 < gramQuadratic D d a x)
    (i : Fin n) {v : Fin n → ℝ} (hv : v i = 0) (hv' : v ≠ 0)
    (H : (Fin n → ℝ) → ℝ) :
    (∫ t, H (Function.update v i t) *
      (radialConstant n * gramQuadratic D d a (Function.update v i t) ^ (-(n : ℝ)/2))) =
      rayJacobian D d a K v *
      ∫ y, H (Function.update v i (rayScale D d a K v * y)) *
        angularKernel n (exitX D d a K i v) y := by
  have hq := hpd v hv'
  let b := rayScale D d a K v
  have hb : 0 < b := (rayScale_facts i hK hv hq).1
  have hpos (y : ℝ) : 0 < 1 + (2*exitX D d a K i v*y + y^2) / n := by
    have hne : Function.update v i (b*y) ≠ 0 := by
      intro he
      apply hv'
      funext j
      by_cases hj : j = i
      · simp [hj, hv]
      simpa [hj] using congrFun he j
    have hp := hpd _ hne
    rw [ray_quadratic hs hz hda hK i hv hq] at hp
    exact pos_of_mul_pos_right hp hq.le
  let f := fun t => H (Function.update v i t) *
    (radialConstant n * gramQuadratic D d a (Function.update v i t) ^ (-(n : ℝ)/2))
  have ht : (∫ t, f t) = b * ∫ y, f (b*y) := by
    rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hb), smul_eq_mul,
      mul_inv_cancel_left₀ hb.ne']
  refine ht.trans ?_
  rw [← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  unfold f b rayJacobian angularKernel
  rw [ray_quadratic hs hz hda hK i hv hq, Real.mul_rpow hq.le (hpos y).le]
  ring

/-- The selected coordinate lies in `s`; all other coordinates are positive.
The relevant `s` are the positive ray and the whole real line. -/
def raySection (i : Fin n) (s : Set ℝ) :=
  freedCone i ∩ (fun w : Fin n → ℝ => w i) ⁻¹' s

theorem raySection_Ioi (i : Fin n) : raySection i (Set.Ioi 0) = positiveCone n := by
  ext w
  exact ⟨fun h j => by
    by_cases hj : j = i
    · subst j; exact h.2
    · exact h.1 j hj, fun h => ⟨fun j _ => h j, h i⟩⟩

theorem raySection_univ (i : Fin n) : raySection i Set.univ = freedCone i := by
  simp [raySection]

/-- A chart on the deleted directions. The coordinate `j` is fixed to one
and `j.succAbove k` is set to zero. -/
def deletedChart (j : Fin (m+2)) (k : Fin (m+1)) (z : Fin m → ℝ) :=
  insertAt j 1 (insertAt k 0 z)

private theorem chart_update (j : Fin (m+2)) (k : Fin (m+1)) (z : Fin m → ℝ) (t : ℝ) :
    insertAt j 1 (insertAt k t z) = Function.update (deletedChart j k z) (j.succAbove k) t := by
  funext l
  by_cases hl : l = j
  · subst l
    rw [Function.update_of_ne (j.succAbove_ne k).symm]
    simp [deletedChart]
  obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hl
  by_cases hr : r = k
  · subst r; simp
  have hne : j.succAbove r ≠ j.succAbove k := fun h => hr (Fin.succAbove_right_injective h)
  rw [Function.update_of_ne hne]
  obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hr
  simp [deletedChart]

/-- The unnormalized transverse expectation, including the radial Jacobian. -/
def rayMarginal (D : Operator (Fin n)) (d a K : ℝ) (i : Fin n) (s : Set ℝ)
    (H : (Fin n → ℝ) → ℝ) (v : Fin n → ℝ) :=
  if v ∈ freedCone i then rayJacobian D d a K v *
    ∫ y in s, H (Function.update v i (rayScale D d a K v * y)) *
      angularKernel n (exitX D d a K i v) y else 0

private theorem section_slice (hs : SymmetricDeformation D) (hz : ZeroDiagonal D)
    (hda : d+a = 1) (hK : 0 < K) (hpd : ∀ x ≠ 0, 0 < gramQuadratic D d a x)
    (i : Fin n) {v : Fin n → ℝ} (hv : v i = 0) (hv' : v ≠ 0)
    {s : Set ℝ} (hms : MeasurableSet s) (hrs : ∀ r : ℝ, 0 < r → ∀ y, r*y ∈ s ↔ y ∈ s)
    (H : (Fin n → ℝ) → ℝ) :
    (∫ t, (raySection i s).indicator H (Function.update v i t) *
      (radialConstant n * gramQuadratic D d a (Function.update v i t) ^ (-(n : ℝ)/2))) =
      rayMarginal D d a K i s H v := by
  rw [ray_slice hs hz hda hK hpd i hv hv']
  have hb := (rayScale_facts i hK hv (hpd v hv')).1
  have he (y : ℝ) : Function.update v i (rayScale D d a K v * y) ∈ raySection i s ↔
      v ∈ freedCone i ∧ y ∈ s := by
    simp only [raySection, Set.mem_inter_iff, Set.mem_preimage, Function.update_self,
      hrs _ hb]
    refine and_congr ?_ Iff.rfl
    constructor
    · intro h j hj
      simpa only [Function.update_of_ne hj] using h j hj
    · intro h j hj
      rw [Function.update_of_ne hj]
      exact h j hj
  unfold rayMarginal
  by_cases hx : v ∈ freedCone i
  · rw [ite_eq_left hx, ← integral_indicator hms]
    congr 1
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ s <;> simp [Set.indicator, he, hx, hy]
  · simp [Set.indicator, he, hx]

/-- Disintegrate a homogeneous statistic against the actual unnormalized
Gaussian. The same transverse weight occurs for the positive and freed rays.
No conditional density at a fixed Euclidean transverse point is used. -/
theorem conditional_ray_integral {D : Operator (Fin (m+2))}
    (hs : SymmetricDeformation D) (hz : ZeroDiagonal D) (hda : d+a = 1)
    (hK : 0 < K) (hpd : ∀ x ≠ 0, 0 < gramQuadratic D d a x)
    (j : Fin (m+2)) (k : Fin (m+1))
    {s : Set ℝ} (hms : MeasurableSet s) (hrs : ∀ r : ℝ, 0 < r → ∀ y, r*y ∈ s ↔ y ∈ s)
    {H : (Fin (m+2) → ℝ) → ℝ} (hm : Measurable H)
    (hr : ∀ (r : ℝ), 0 < r → ∀ x, H (r • x) = H x)
    (hi : IntegrableOn (fun x => H x * gauss (gramQuadratic D d a) x)
      (raySection (j.succAbove k) s)) :
    let i := j.succAbove k
    let g := fun z => rayMarginal D d a K i s H (deletedChart j k z)
    Integrable g ∧
    (∫ x in raySection i s, H x * gauss (gramQuadratic D d a) x) = ∫ z, g z := by
  let i := j.succAbove k
  let A := raySection i s
  let Q := gramQuadratic D d a
  let F := A.indicator H
  have ha : MeasurableSet A :=
    (open_freedCone i).measurableSet.inter ((measurable_pi_apply i) hms)
  have hf : Integrable (fun x => F x * gauss Q x) := by
    refine ((integrable_indicator_iff ha).mpr hi).congr (Filter.Eventually.of_forall fun x => ?_)
    exact Set.indicator_mul_left A H (gauss Q)
  have hfr (r : ℝ) (hp : 0 < r) (x) : F (r • x) = F x := by
    have he : r • x ∈ A ↔ x ∈ A := by
      simp only [A, raySection, freedCone, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_preimage, Pi.smul_apply, smul_eq_mul, mul_pos_iff_of_pos_left hp, hrs _ hp]
    simp only [F, Set.indicator, he, hr r hp]
  have hfz (x) (hx : x j ≤ 0) : F x = 0 := by
    exact Set.indicator_of_notMem (fun ha : x ∈ A =>
      (ha.1 j (j.succAbove_ne k).symm).not_ge hx) H
  obtain ⟨hg, hval⟩ := projective_gaussian (by omega) j (gramQuadratic_continuous D d a)
    hpd (gramQuadratic_smul D d a) (hm.indicator ha) hfr hf hfz
  obtain ⟨hu, hv⟩ := slice_integral k hg
  let g := fun z => rayMarginal D d a K i s H (deletedChart j k z)
  have hslice (z : Fin m → ℝ) :
      (∫ t, F (insertAt j 1 (insertAt k t z)) *
        (radialConstant (m+2) * Q (insertAt j 1 (insertAt k t z)) ^ (-((m+2 : ℕ) : ℝ)/2))) =
        g z := by
    simp only [chart_update]
    exact section_slice hs hz hda hK hpd i (by simp [deletedChart, i])
      (fun he => by simpa [deletedChart] using congrFun he j) hms hrs H
  have hval' : (∫ x in A, H x * gauss Q x) = ∫ x, F x * gauss Q x := by
    rw [← integral_indicator ha]
    simp only [F, Set.indicator_mul_left]
  exact ⟨hu.congr (Filter.Eventually.of_forall hslice), hval'.trans (hval.trans
    (hv.trans (integral_congr_ae (Filter.Eventually.of_forall hslice))))⟩

/-- The conditional factor `Z` in the coordinates `wᵢ = ρ √K y`. -/
def angularZ (n : ℕ) (x y : ℝ) : ℝ := (Real.sqrt (1 + (2*x*y + y^2) / n))⁻¹

theorem ray_angular_coordinates (hs : SymmetricDeformation D) (hz : ZeroDiagonal D)
    (hda : d+a = 1) (hK : 0 < K) (i : Fin n)
    {v : Fin n → ℝ} (hv : v i = 0) (hq : 0 < gramQuadratic D d a v) (y : ℝ) :
    let x := exitX D d a K i v
    let W := angularW D d a K (Function.update v i (rayScale D d a K v * y))
    W i = Real.sqrt K * y * angularZ n x y ∧
      gram D d a W i = Real.sqrt K * (x+y) * angularZ n x y := by
  intro x W
  let b := rayScale D d a K v
  let u := Function.update v i (b*y)
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hb : Real.sqrt (n*K) / Real.sqrt (gramQuadratic D d a u) * b =
      Real.sqrt K * angularZ n x y := by
    unfold u b
    rw [ray_quadratic hs hz hda hK i hv hq, Real.sqrt_mul hq.le]
    unfold rayScale angularZ x
    rw [div_eq_mul_inv, mul_inv]
    have h₁ := (Real.sqrt_pos.mpr hq).ne'
    have h₂ := (Real.sqrt_pos.mpr (mul_pos hn hK)).ne'
    field_simp
  have hg (r : ℝ) : gram D d a (r • u) i = r * gram D d a u i := by
    simp only [gram, map_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    ring
  have hgu : gram D d a u i = b * (x+y) := by
    unfold u
    rw [gram_update hz hda i hv, (rayScale_facts i hK hv hq).2.2, mul_add]
  change angularW D d a K u i = _ ∧ gram D d a (angularW D d a K u) i = _
  have hui : u i = b*y := Function.update_self _ _ _
  constructor
  · rw [angularW, Pi.smul_apply, smul_eq_mul, hui, ← mul_assoc, hb, mul_right_comm]
  · rw [angularW, hg, hgu, ← mul_assoc, hb, mul_right_comm]

/-- Transfer an inequality on the integrated positive ray to the corresponding
freed-coordinate cone. This form avoids dividing by the conditional mass. -/
theorem conditional_ray_le (hn : 1 < n) (hs : SymmetricDeformation D) (hz : ZeroDiagonal D)
    (hda : d+a = 1) (hK : 0 < K) (hpd : ∀ x ≠ 0, 0 < gramQuadratic D d a x)
    (hig : Integrable (gauss (gramQuadratic D d a))) (i : Fin n)
    {H : (Fin n → ℝ) → ℝ} {c : ℝ} (hm : Measurable H)
    (hr : ∀ (r : ℝ), 0 < r → ∀ x, H (r • x) = H x)
    (hi : IntegrableOn (fun x => H x * gauss (gramQuadratic D d a) x) (positiveCone n))
    (hcmp : ∀ v ∈ freedCone i, v i = 0 → v ≠ 0 →
      (∫ y in Set.Ioi (0 : ℝ), H (Function.update v i (rayScale D d a K v * y)) *
        angularKernel n (exitX D d a K i v) y) ≤
        c * ∫ y, angularKernel n (exitX D d a K i v) y) :
    (∫ x in positiveCone n, H x * gauss (gramQuadratic D d a) x) ≤
      c * ∫ x in freedCone i, gauss (gramQuadratic D d a) x := by
  obtain _ | _ | m := n
  · omega
  · omega
  have : Nontrivial (Fin (m+2)) := inferInstance
  obtain ⟨j, hji⟩ := exists_ne i
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji.symm
  obtain ⟨ha, ea⟩ := conditional_ray_integral hs hz hda hK hpd j k
    (s := Set.Ioi 0) measurableSet_Ioi (fun r hp y => mul_pos_iff_of_pos_left hp)
    hm hr (by rwa [raySection_Ioi])
  obtain ⟨hb, eb⟩ := conditional_ray_integral hs hz hda hK hpd j k
    (s := Set.univ) MeasurableSet.univ (fun _ _ _ => Iff.rfl)
    (H := fun _ => c) measurable_const (fun _ _ _ => rfl) (hig.const_mul c).integrableOn
  rw [raySection_Ioi] at ea
  rw [raySection_univ, integral_const_mul] at eb
  rw [ea, eb]
  apply integral_mono ha hb
  intro z
  let v := deletedChart j k z
  have hv : v (j.succAbove k) = 0 := by simp [v, deletedChart]
  have hv' : v ≠ 0 := by intro he; simpa [v, deletedChart] using congrFun he j
  have hq := hpd v hv'
  have hscale := (rayScale_facts _ hK hv hq).1
  have hj : 0 ≤ rayJacobian D d a K v :=
    mul_nonneg (mul_nonneg hscale.le (radialConstant_pos _).le) (Real.rpow_nonneg hq.le _)
  dsimp only [rayMarginal]
  split
  · rename_i hm'
    rw [Measure.restrict_univ, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hcmp v hm' hv hv') hj
  · exact le_rfl

theorem orthant_eq_positiveCone (n : ℕ) :
    orthant (Fin n) = volume.restrict (positiveCone n) := by
  apply Measure.restrict_congr_set
  have h (i : Fin n) : ∀ᵐ x : Fin n → ℝ ∂volume, x i ≠ 0 :=
    Measure.ae_eval_ne (fun _ => (volume : Measure ℝ)) i 0
  filter_upwards [ae_all_iff.mpr h] with x hx
  exact ⟨fun hw i => lt_of_le_of_ne (hw i) (hx i).symm, fun hw i => (hw i).le⟩

/-- Expectations of homogeneous statistics are unchanged by scaling the
temperature from `K` to one, as used by the Gaussian definition of price. -/
theorem homogeneous_gaussian_integral (hM : Signed (gram D d a) K)
    (hn : 0 < (n : ℝ)) (hK : 0 < K) {H : (Fin n → ℝ) → ℝ}
    (hr : ∀ (r : ℝ), 0 < r → ∀ x, H (r • x) = H x)
    (hi : Integrable (fun x => H x * density (gram D d a) K x) (orthant (Fin n))) :
    let Q := gramQuadratic D d a
    let M := mass (gram D d a) K / Real.sqrt K ^ n
    IntegrableOn (fun x => H x * gauss Q x) (positiveCone n) ∧
    (∫ x in positiveCone n, H x * gauss Q x) =
      M * ∫ x, H x * density (gram D d a) K x ∂orthant (Fin n) := by
  let A := positiveCone n
  let f := fun x => H x * density (gram D d a) K x
  let g := fun x => H x * gauss (gramQuadratic D d a) x
  let s := Real.sqrt K
  let m := mass (gram D d a) K
  have hs : 0 < s := Real.sqrt_pos.mpr hK
  have hm : 0 < m := mass_pos hM (gram_continuous D d a) hK (by simpa using hn)
  have ha : MeasurableSet A := open_positiveCone.measurableSet
  have he (x) : A.indicator g x = m * A.indicator f (s • x) := by
    have hx : s • x ∈ A ↔ x ∈ A := by
      simp only [A, positiveCone, Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul,
        mul_pos_iff_of_pos_left hs]
    by_cases hv : x ∈ A
    · rw [Set.indicator_of_mem hv, Set.indicator_of_mem (hx.mpr hv)]
      change H x * Real.exp (-gramQuadratic D d a x / 2) =
        m * (H (s • x) * (Real.exp (-gramQuadratic D d a (s • x) / (2*K)) / m))
      rw [hr s hs, gramQuadratic_smul, show s^2 = K from Real.sq_sqrt hK.le,
        mul_left_comm, mul_div_cancel₀ _ hm.ne']
      congr 2
      field_simp
    · simp only [Set.indicator, hx, hv, ite_false, mul_zero]
  rw [orthant_eq_positiveCone] at hi ⊢
  have hfi : Integrable (A.indicator f) := (integrable_indicator_iff ha).mpr hi
  change IntegrableOn g A ∧ (∫ x in A, g x) = m / s^n * ∫ x in A, f x
  rw [← integrable_indicator_iff ha, ← integral_indicator ha, funext he]
  refine ⟨(hfi.comp_smul hs.ne').const_mul _, ?_⟩
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume (A.indicator f) s
    (hR := hs.le), Module.finrank_pi, Fintype.card_fin, smul_eq_mul, integral_indicator ha,
    div_eq_mul_inv, mul_assoc]

private theorem angular_affine_mean (hM : Signed (gram D d a) K)
    (hn : 0 < (n : ℝ)) (hK : 0 < K) (i : Fin n) (u v b : ℝ) :
    let ρ := density (gram D d a) K
    let W := angularW D d a K
    let H := fun w => u * W w i + v * gram D d a (W w) i + b
    let m := angularMean D d a K
    Measurable H ∧ Integrable (fun w => H w * ρ w) (orthant (Fin n)) ∧
      (∫ w, H w * ρ w ∂orthant (Fin n)) = u * m i + v * gram D d a m i + b := by
  intro ρ W H m
  let L : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => u * x i + v * gram D d a x i
      map_add' := by
        intro x y
        simp only [gram, map_add, Pi.add_apply, sum_add_distrib]
        ring
      map_smul' := by
        intro r x
        simp only [gram, map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
        ring }
  let T := LinearMap.toContinuousLinearMap L
  have hm : Measurable W :=
    (measurable_const.div (gramQuadratic_continuous D d a).sqrt.measurable).smul measurable_id
  have h := density_law hM (gram_continuous D d a) hK (by simpa using hn) D
  have hw : Integrable (fun w => ρ w • W w) (orthant (Fin n)) := by
    refine (h.finite.mul_const (n : ℝ)).mono' (h.cont.measurable.smul hm).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ici (a := (0 : Fin n → ℝ)))] with w hw
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (show 0 < ρ w from h.pos w)]
    exact mul_le_mul_of_nonneg_left (angularW_norm_le hM hn hK hw) (h.pos w).le
  have hv : (∫ w, ρ w • W w ∂orthant (Fin n)) = m := by
    funext j
    rw [eval_integral (f := fun w => ρ w • W w) hw.eval]
    exact integral_congr_ae (Filter.Eventually.of_forall fun w => mul_comm (ρ w) (W w j))
  have he (w) : H w * ρ w = T (ρ w • W w) + b * ρ w := by
    rw [map_smul, smul_eq_mul]
    change (T (W w) + b) * ρ w = _
    ring
  have hi := T.integrable_comp hw
  refine ⟨(T.continuous.measurable.comp hm).add measurable_const, ?_, ?_⟩
  · simp only [he]
    exact hi.add (h.finite.const_mul _)
  · simp only [he]
    rw [integral_add hi (h.finite.const_mul _), T.integral_comp_comm hw, hv, integral_const_mul]
    rw [h.prob, mul_one]
    rfl

/-- Joint disintegration of the angular coordinate and its Gram image.
With `(u,v,b)` respectively `(1,0,0)`, `(0,1,0)`, `(0,0,1)` the inner
integrals are the numerators of `ℓ`, `h`, and their common denominator `M`. -/
theorem conditional_affine_integral {D : Operator (Fin (m+2))}
    (hM : Signed (gram D d a) K) (hs : SymmetricDeformation D) (hz : ZeroDiagonal D)
    (hda : d+a = 1) (hK : 0 < K) (hpd : ∀ x ≠ 0, 0 < gramQuadratic D d a x)
    (j : Fin (m+2)) (k : Fin (m+1)) (u v b : ℝ) :
    let i := j.succAbove k
    let μ := angularMean D d a K
    let G := fun z =>
      let w := deletedChart j k z
      let x := exitX D d a K i w
      if w ∈ freedCone i then rayJacobian D d a K w *
        ∫ y in Set.Ioi (0 : ℝ), (u * (Real.sqrt K * y * angularZ (m+2) x y) +
          v * (Real.sqrt K * (x+y) * angularZ (m+2) x y) + b) * angularKernel (m+2) x y
      else 0
    Integrable G ∧
    mass (gram D d a) K / Real.sqrt K ^ (m+2) *
      (u * μ i + v * gram D d a μ i + b) = ∫ z, G z := by
  intro i μ G
  let W := angularW D d a K
  let H := fun w => u * W w i + v * gram D d a (W w) i + b
  have hn : 0 < ((m+2 : ℕ) : ℝ) := by positivity
  have hr (r : ℝ) (hp : 0 < r) (x) : H (r • x) = H x := by
    unfold H W
    rw [angularW_smul D d a K hp]
  obtain ⟨hm, hi, he⟩ := angular_affine_mean hM hn hK i u v b
  obtain ⟨hi', he'⟩ := homogeneous_gaussian_integral hM hn hK hr hi
  obtain ⟨ha, ea⟩ := conditional_ray_integral hs hz hda hK hpd j k
    (s := Set.Ioi 0) measurableSet_Ioi (fun r hp _ => mul_pos_iff_of_pos_left hp)
    (H := H) hm hr (by rwa [raySection_Ioi])
  have hslice (z : Fin m → ℝ) :
      rayMarginal D d a K i (Set.Ioi 0) H (deletedChart j k z) = G z := by
    let w := deletedChart j k z
    have hw : w i = 0 := by simp [w, i, deletedChart]
    have hw' : w ≠ 0 := by intro h; simpa [w, deletedChart] using congrFun h j
    dsimp only [rayMarginal, G]
    split
    · congr 1
      apply integral_congr_ae
      filter_upwards with y
      obtain ⟨h₁, h₂⟩ := ray_angular_coordinates hs hz hda hK i hw (hpd w hw') y
      unfold w at h₁ h₂
      unfold H W
      rw [h₁, h₂]
    · rfl
  rw [raySection_Ioi, he'] at ea
  unfold H W at ea
  rw [he] at ea
  exact ⟨ha.congr (Filter.Eventually.of_forall hslice),
    ea.trans (integral_congr_ae (Filter.Eventually.of_forall hslice))⟩

/-- A one-variable integrated affine comparison implies the corresponding
centroid and price inequality. Taking `c = 0` gives a pure centroid test;
using both signs gives equality when the conditional identity is exact. -/
theorem conditional_affine_le (hn : 1 < n) (hM : Signed (gram D d a) K)
    (hs : SymmetricDeformation D) (hz : ZeroDiagonal D) (hda : d+a = 1)
    (hK : 0 < K) (hpd : ∀ x ≠ 0, 0 < gramQuadratic D d a x)
    (hig : Integrable (gauss (gramQuadratic D d a))) (i : Fin n) (u v b c : ℝ)
    (hcmp : ∀ x : ℝ, x^2 < n →
      (∃ w ∈ freedCone i, w i = 0 ∧ w ≠ 0 ∧ x = exitX D d a K i w) →
      (∫ y in Set.Ioi (0 : ℝ), (u * (Real.sqrt K * y * angularZ n x y) +
        v * (Real.sqrt K * (x+y) * angularZ n x y) + b) * angularKernel n x y) ≤
        c * (2 * angularM n 0 * angularG₀ n x)) :
    let m := angularMean D d a K
    u * m i + v * gram D d a m i + b ≤ c * rayMean (gramQuadratic D d a) i := by
  let Q := gramQuadratic D d a
  let W := angularW D d a K
  let H := fun w => u * W w i + v * gram D d a (W w) i + b
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hr (r : ℝ) (hp : 0 < r) (x) : H (r • x) = H x := by
    unfold H W
    rw [angularW_smul D d a K hp]
  obtain ⟨hm, hi, he⟩ := angular_affine_mean hM hn' hK i u v b
  obtain ⟨hi', he'⟩ := homogeneous_gaussian_integral hM hn' hK hr hi
  have ht := conditional_ray_le hn hs hz hda hK hpd hig i (H := H) (c := c) hm hr hi' (by
    intro w hw hw₀ hne
    have hw' : 0 ≤ w := fun j => by
      by_cases hj : j = i
      · simp [hj, hw₀]
      exact (hw j hj).le
    have hx : exitX D d a K i w ^ 2 < (n : ℝ) := by
      have h := exitX_strict hM hs hz hda hK hpd hw' i
      rw [Real.lt_sqrt (abs_nonneg _), sq_abs] at h
      exact h
    rw [angularKernel_whole hn hx]
    refine le_trans (le_of_eq ?_) (hcmp _ hx ⟨w,hw,hw₀,hne,rfl⟩)
    apply integral_congr_ae
    filter_upwards with y
    obtain ⟨h₁, h₂⟩ := ray_angular_coordinates hs hz hda hK i hw₀ (hpd w hne) y
    unfold H W
    rw [h₁, h₂])
  have h := density_law hM (gram_continuous D d a) hK (by simpa using hn') D
  have hmass : (∫ w in positiveCone n, gauss Q w) =
      mass (gram D d a) K / Real.sqrt K ^ n := by
    simpa only [one_mul, h.prob, mul_one] using (homogeneous_gaussian_integral hM hn' hK
      (H := fun _ => 1) (fun _ _ _ => rfl) (by simpa only [one_mul] using h.finite)).2
  have hp : 0 < mass (gram D d a) K / Real.sqrt K ^ n :=
    div_pos (mass_pos hM (gram_continuous D d a) hK (by simpa using hn'))
      (pow_pos (Real.sqrt_pos.mpr hK) _)
  have hprice := (rayRatio_integral (gramQuadratic_continuous D d a) hig i).2
  unfold rayMean
  unfold Q at hmass
  rw [hprice, hmass, ← mul_div_assoc, le_div_iff₀ hp, mul_comm]
  rw [he'] at ht
  unfold H W at ht
  rw [he] at ht
  exact ht

end

end SphericalCovering.AngularLoss
