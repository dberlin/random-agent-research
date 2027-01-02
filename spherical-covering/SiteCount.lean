module

public import SimplexEndpoint
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

/-! Schejter, *The vertex index of the Euclidean ball*, §§2–5. We work
with the actual supported fan, including in the presence of repeated sites.
An affine first variation of the exponential gauge gives the cone-volume
identities without integration on the faces of a polytope. -/

noncomputable section
namespace SphericalCovering
namespace SiteCount
open Module MeasureTheory Measure Finset Real Filter
open scoped RealInnerProductSpace Classical Topology

variable {E I ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} {v : ι → E} {B : I → Basis (Fin n) ℝ E} {r : ℝ}
  [FiniteDimensional ℝ E]

section Measures
variable [MeasurableSpace E] [BorelSpace E]

private def weight (b : Basis (Fin n) ℝ E) : ℝ :=
  ((volume.map b.equivFun).addHaarScalarFactor volume : ℝ)

private lemma weight_pos (b : Basis (Fin n) ℝ E) : 0 < weight b :=
  NNReal.coe_pos.mpr (addHaarScalarFactor_pos_of_isAddHaarMeasure _ _)

private lemma exponential (b : Basis (Fin n) ℝ E) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (s : ℝ) : (∫ x in basisInterior b, exp (s - ∑ i, a i * b.equivFun x i)) =
      weight b * (exp s * ∏ i, (a i)⁻¹) := by
  let ν := (volume : Measure E).map b.equivFun
  let f (y : Fin n → ℝ) := exp (s - ∑ i, a i * y i)
  have hf : Continuous f := by unfold f; fun_prop
  have hm : Measurable b.equivFun := b.equivFun.continuous_of_finiteDimensional.measurable
  have he := setIntegral_map (μ := (volume : Measure E)) open_positiveCone.measurableSet
    hf.aestronglyMeasurable hm.aemeasurable
  unfold basisInterior
  rw [← he]
  change (∫ y in positiveCone n, f y ∂ν) = _
  conv_lhs => rw [isAddLeftInvariant_eq_smul ν volume, Measure.restrict_smul,
    integral_smul_nnreal_measure]
  change weight b * (∫ y in positiveCone n, f y) = _
  have he' (y : Fin n → ℝ) : f y = exp s * ∏ i, exp (-a i * y i) := by
    simp only [f,← Real.exp_sum,neg_mul,sum_neg_distrib,sub_eq_add_neg,Real.exp_add]
  have hs : positiveCone n = Set.univ.pi (fun _ : Fin n => Set.Ioi (0:ℝ)) := by
    ext x; simp [positiveCone,Set.mem_pi]
  simp_rw [he']
  rw [integral_const_mul,hs,volume_pi,Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (fun i (x : ℝ) => exp (-a i * x))]
  have hp (i) : (∫ x in Set.Ioi (0:ℝ), exp (-a i*x)) = (a i)⁻¹ := by
    rw [integral_exp_mul_Ioi (neg_neg_of_pos (ha i))]
    simp
  simp only [hp]

private def stretch (u : E) (t : ℝ) : E →ₗ[ℝ] E where
  toFun x := x + (t*⟪u,x⟫) • u
  map_add' x y := by simp only [inner_add_right,mul_add,add_smul]; abel
  map_smul' a x := by simp only [smul_add,smul_smul,real_inner_smul_right,RingHom.id_apply]; ring_nf

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma stretch_det (e : OrthonormalBasis (Fin n) ℝ E) (k : Fin n) (t : ℝ) :
    LinearMap.det (stretch (e k) t) = 1+t := by
  let a : Fin n → ℝ := fun i => if i = k then 1+t else 1
  have he (j) : stretch (e k) t (e.toBasis j) = a j • e.toBasis j := by
    simp only [stretch,LinearMap.coe_mk,AddHom.coe_mk,OrthonormalBasis.coe_toBasis,e.inner_eq_ite,a]
    by_cases h : j = k
    · subst j; simp [add_smul]
    simp [h,Ne.symm h]
  have hd : LinearMap.toMatrix e.toBasis e.toBasis (stretch (e k) t) = Matrix.diagonal a := by
    ext i j
    simp only [LinearMap.toMatrix_apply,he,map_smul,Basis.repr_self,Finsupp.smul_apply,
      Finsupp.single_apply,Matrix.diagonal_apply,smul_eq_mul]
    by_cases h : i = j
    · simp [h]
    simp [h,Ne.symm h]
  rw [← LinearMap.det_toMatrix e.toBasis,hd,Matrix.det_diagonal]
  simp [a]

variable [Fintype I]

private def model (B : I → Basis (Fin n) ℝ E) (s : I → ℝ) (a : I → Fin n → ℝ) (x : E) :=
  ∑ c, (basisInterior (B c)).indicator
    (fun z => exp (s c - ∑ i, a c i * (B c).equivFun z i)) x

private lemma model_integral (B : I → Basis (Fin n) ℝ E) (s : I → ℝ) (a : I → Fin n → ℝ)
    (ha : ∀ c i, 0 < a c i) :
    (∫ x, model B s a x) = ∑ c, weight (B c) * (exp (s c) * ∏ i, (a c i)⁻¹) := by
  unfold model
  rw [integral_finsetSum]
  · simp only [integral_indicator (open_basisInterior _).measurableSet,exponential _ _ (ha _) _]
  intro c _
  apply IntegrableOn.integrable_indicator _ (open_basisInterior _).measurableSet
  by_contra hn
  have hh := exponential (B c) _ (ha c) (s c)
  rw [integral_undef hn] at hh
  exact (mul_pos (weight_pos _) (mul_pos (exp_pos _) (prod_pos fun i _ => inv_pos.mpr (ha c i)))).ne hh

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma model_eq (hf : IsCompleteFan B) (s : I → ℝ) (a : I → Fin n → ℝ) {x : E}
    {c} (hx : x ∈ basisInterior (B c)) :
    model B s a x = exp (s c - ∑ i, a c i * (B c).equivFun x i) := by
  unfold model
  rw [sum_eq_single_of_mem c (mem_univ _),Set.indicator_of_mem hx]
  intro d _ hd
  exact Set.indicator_of_notMem (fun h => Set.disjoint_left.mp (hf.disjoint hd) h hx) _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma gauge_le (hs : SupportedFan v B) (x y : E) (hy : ∀ i, ⟪y,v i⟫ ≤ 1) :
    model B 0 1 x ≤ exp (-⟪y,x⟫) := by
  by_cases hx : ∃ c, x ∈ basisInterior (B c)
  · obtain ⟨c,hc⟩ := hx
    rw [model_eq hs.fan _ _ hc]
    simp only [Pi.zero_apply,Pi.one_apply,one_mul,zero_sub,exp_le_exp,neg_le_neg_iff]
    conv_lhs => rw [← (B c).sum_equivFun x,inner_sum]
    apply sum_le_sum
    intro i _
    obtain ⟨j,hj⟩ := hs.sites c i
    rw [real_inner_smul_right,← hj]
    exact mul_le_of_le_one_right (hc i).le (hy j)
  push Not at hx
  simpa only [model,Set.indicator_of_notMem (hx _),sum_const_zero] using (exp_pos (-⟪y,x⟫)).le

private lemma change (B : I → Basis (Fin n) ℝ E) (e : OrthonormalBasis (Fin n) ℝ E)
    (k : Fin n) (q t : ℝ) (ht : 0 < 1+t) :
    (∫ x, model B 0 1 (stretch (e k) t x - (t*q) • e k)) =
      (1+t)⁻¹ * ∑ c, weight (B c) := by
  let f := fun x => model B 0 1 (x - (t*q) • e k)
  have hd : LinearMap.det (stretch (e k) t) ≠ 0 := (stretch_det e k t).trans_ne ht.ne'
  have hm : Measurable (model B 0 1) := by
    unfold model
    refine Finset.measurable_fun_sum _ fun c _ => Measurable.indicator ?_
      (open_basisInterior _).measurableSet
    have h (i) : Continuous (fun x => (B c).equivFun x i) :=
      (continuous_apply i).comp (B c).equivFun.continuous_of_finiteDimensional
    exact Continuous.measurable (by fun_prop)
  have hf : Measurable f := hm.comp (measurable_id.sub measurable_const)
  have hl := (stretch (e k) t).continuous_of_finiteDimensional.measurable
  change (∫ x, f (stretch (e k) t x)) = _
  rw [← integral_map hl.aemeasurable hf.aestronglyMeasurable,
    map_linearMap_addHaar_eq_smul_addHaar _ hd,integral_smul_measure,stretch_det,
    ENNReal.toReal_ofReal (abs_nonneg _),abs_of_pos (inv_pos.mpr ht),smul_eq_mul]
  unfold f
  rw [integral_sub_right_eq_self,model_integral B 0 1 (fun _ _ => zero_lt_one)]
  simp

private lemma variation (hs : SupportedFan v B) (e : OrthonormalBasis (Fin n) ℝ E)
    (k : Fin n) (q : ℝ) (y : I → E) (hy : ∀ c i, ⟪y c,v i⟫ ≤ 1)
    (he : ∀ c i, ⟪y c,B c i⟫ = 1) (t : ℝ) (ht : 0 < 1+t)
    (ha : ∀ c i, 0 < 1+t*(⟪y c,e k⟫*⟪e k,B c i⟫)) :
    (1+t)⁻¹ * (∑ c, weight (B c)) ≤
      ∑ c, weight (B c) * (exp (t*(q*⟪y c,e k⟫)) * ∏ i, (1+t*(⟪y c,e k⟫*⟪e k,B c i⟫))⁻¹) := by
  let a (c : I) (i : Fin n) := 1+t*(⟪y c,e k⟫*⟪e k,B c i⟫)
  let s (c) := t*(q*⟪y c,e k⟫)
  have hI : Nonempty I := (hs.fan.complete 0).nonempty
  rw [← change B e k q t ht,← model_integral B s a ha]
  apply integral_mono_ae
  · by_contra h
    have hh := change B e k q t ht
    rw [integral_undef h] at hh
    exact (mul_pos (inv_pos.mpr ht) (sum_pos (fun _ _ => weight_pos _) univ_nonempty)).ne hh
  · by_contra h
    have hh := model_integral B s a ha
    rw [integral_undef h] at hh
    exact (sum_pos (fun c _ => mul_pos (weight_pos _) (mul_pos (exp_pos _)
      (prod_pos fun i _ => inv_pos.mpr (ha c i)))) univ_nonempty).ne hh
  filter_upwards [hs.fan.interior_partition (Measure.AbsolutelyContinuous.rfl (μ := volume))]
    with x hx
  obtain ⟨c,hc,_⟩ := hx
  rw [model_eq hs.fan _ _ hc]
  apply (gauge_le hs _ (y c) (hy c)).trans
  apply le_of_eq
  congr 1
  have h (z : E) : ⟪z,x⟫ = ∑ i, (B c).equivFun x i * ⟪z,B c i⟫ := by
    conv_lhs => rw [← (B c).sum_equivFun x,inner_sum]
    simp only [real_inner_smul_right]
  simp only [stretch,LinearMap.coe_mk,AddHom.coe_mk,inner_sub_right,inner_add_right,
    real_inner_smul_right,h,he,a,s,mul_one,add_mul,one_mul,sum_add_distrib]
  simp only [mul_assoc,← mul_sum,mul_comm (⟪e k,B c _⟫)]
  ring

private lemma dprod (d : Fin n → ℝ) (s : Finset (Fin n)) :
    HasDerivAt (fun t : ℝ => ∏ i ∈ s, (1+t*d i)⁻¹) (-(∑ i ∈ s, d i)) 0 := by
  induction s using Finset.induction_on with
  | empty => simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ))
  | @insert i s hi ih =>
    simp only [prod_insert hi,sum_insert hi]
    have hd := (((hasDerivAt_id' (0 : ℝ)).mul_const (d i)).const_add 1).inv (by simp)
    simpa [neg_add,add_comm] using hd.fun_mul ih

private lemma centroid (hs : SupportedFan v B) (e : OrthonormalBasis (Fin n) ℝ E)
    (k : Fin n) (q : ℝ) (y : I → E) (hy : ∀ c i, ⟪y c,v i⟫ ≤ 1)
    (he : ∀ c i, ⟪y c,B c i⟫ = 1) :
    ∑ c, weight (B c) * (⟪y c,e k⟫ * ((∑ i, ⟪e k,B c i⟫) - q)) =
      ∑ c, weight (B c) := by
  let d (c : I) (i : Fin n) := ⟪y c,e k⟫ * ⟪e k,B c i⟫
  let f (c : I) (t : ℝ) :=
    weight (B c) * (exp (t*(q*⟪y c,e k⟫)) * ∏ i, (1+t*d c i)⁻¹)
  have hf (c : I) : HasDerivAt (f c)
      (-(weight (B c) * (⟪y c,e k⟫ * ((∑ i, ⟪e k,B c i⟫) - q)))) 0 := by
    refine (((((hasDerivAt_id' (0 : ℝ)).mul_const (q*⟪y c,e k⟫)).exp).fun_mul
      (dprod (d c) univ)).const_mul _).congr_deriv ?_
    simp only [d,zero_mul,exp_zero,one_mul,add_zero,inv_one,prod_const_one,← mul_sum]
    ring
  let W := ∑ c, weight (B c)
  have hm : IsLocalMin (fun t : ℝ => (∑ c, f c t) - (1+t)⁻¹ * W) 0 := by
    have hp (x : ℝ) : ∀ᶠ t : ℝ in 𝓝 0, 0 < 1+t*x :=
      (show Continuous (fun t : ℝ => 1+t*x) by fun_prop).continuousAt.eventually
        (lt_mem_nhds (by simp))
    have hp' : ∀ᶠ t : ℝ in 𝓝 0, ∀ c i, 0 < 1+t*d c i :=
      eventually_all.mpr fun c => eventually_all.mpr fun i => hp _
    filter_upwards [hp',hp 1] with t ht ht'
    have h := variation hs e k q y hy he t (by simpa using ht') ht
    change (∑ c, f c 0) - (1+0)⁻¹ * W ≤ _
    simpa [W,f,d] using sub_nonneg.mpr h
  have hd := hm.hasDerivAt_eq_zero
    ((HasDerivAt.fun_sum (u := univ) fun c _ => hf c).sub
      ((((hasDerivAt_id' (0 : ℝ)).const_add 1).inv (by simp)).mul_const W))
  simp [W,sum_neg_distrib] at hd
  linarith only [hd]

end Measures

/-! Diagonalize the site frame rather than the polar covariance. In this
normalization the whitened frame has squared frame bound `q = n/m`. -/

private lemma tangent {q l a : ℝ} (hq : 0 < q) (ha : 0 < a)
    (he : l*a^2 = q) : (3*q - q^2*l)/2 ≤ a ∧ ((3*q-q^2*l)/2 = a → a = q) := by
  have h : (2*a - (3*q-q^2*l))*a^2 = (a-q)^2*(2*a+q) := by
    linear_combination q^2 * he
  have hp : 0 < 2*a+q := by positivity
  constructor
  · have ht : 0 ≤ 2*a - (3*q-q^2*l) := by
      apply nonneg_of_mul_nonneg_left _ (sq_pos_of_pos ha)
      rw [h]
      positivity
    linarith
  intro hh
  have hz : (a-q)^2*(2*a+q) = 0 := by rw [← h,show 2*a-(3*q-q^2*l)=0 by linarith,zero_mul]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_right hp.ne'))

private def R (v : ι → E) (e : OrthonormalBasis (Fin n) ℝ E) (a : Fin n → ℝ) (x : E) (i : ι) :=
  ∑ k, (a k * ⟪x,e k⟫) * ⟪e k,v i⟫

variable [Fintype ι] [Nonempty ι]

private lemma frame (hc : UnitCapCover v r) (hd : finrank ℝ E = n)
    (hr : r ≤ π) (hp : 0 < cos r) {q : ℝ} (hq : 0 < q)
    (hm : q * (Fintype.card ι : ℝ) = n) :
    ∃ (e : OrthonormalBasis (Fin n) ℝ E) (a : Fin n → ℝ),
      (∀ x, ∑ i, R v e a x i ^ 2 = q * ‖x‖^2) ∧
      (n:ℝ)*q ≤ ∑ k, a k ∧ ((∑ k, a k) ≤ n*q → ∀ k, a k = q) := by
  let A : E →ₗ[ℝ] E := {
    toFun := fun x => ∑ i, ⟪x,v i⟫ • v i
    map_add' := fun x y => by simp only [inner_add_left,add_smul,sum_add_distrib]
    map_smul' := fun a x => by simp only [real_inner_smul_left,mul_smul,smul_sum,
      RingHom.id_apply] }
  have hA (x y : E) : ⟪A x,y⟫ = ∑ i, ⟪x,v i⟫ * ⟪y,v i⟫ := by
    simp only [A,LinearMap.coe_mk,AddHom.coe_mk,sum_inner,real_inner_smul_left,real_inner_comm _ y]
  have hsym : A.IsSymmetric := by
    intro x y
    rw [real_inner_comm (A y) x,hA,hA]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  let e := hsym.eigenvectorBasis hd
  let l := hsym.eigenvalues hd
  have he (k) : A (e k) = l k • e k := hsym.apply_eigenvectorBasis hd k
  have hl (k) : ∑ i, ⟪e k,v i⟫^2 = l k := by
    simp only [sq,← hA,he,real_inner_smul_left,e.inner_eq_ite,ite_true,mul_one]
  have hpos (k) : 0 < l k := by
    rw [← hl]
    obtain ⟨i,hi⟩ := hc.support hr (e k)
    rw [e.norm_eq_one,mul_one] at hi
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_pos (hp.trans_le hi)⟩
  have htrace : ∑ k, l k = (Fintype.card ι : ℝ) := by
    simp_rw [← hl]
    rw [Finset.sum_comm]
    simp [e.sum_sq_inner_right,hc.1]
  let a (k) := √(q/l k)
  have ha (k) : 0 < a k := sqrt_pos.mpr (div_pos hq (hpos k))
  have heq (k) : l k * a k ^ 2 = q := by
    rw [show a k = _ from rfl,sq_sqrt (div_pos hq (hpos k)).le,mul_div_cancel₀ _ (hpos k).ne']
  let b (k) := (3*q - q^2*l k)/2
  have hsum : ∑ k, b k = n*q := by
    simp only [b,← sum_div,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← mul_sum,htrace]
    linear_combination -q/2 * hm
  have hb (k) : b k ≤ a k := (tangent hq (ha k) (heq k)).1
  refine ⟨e,a,?_,hsum ▸ sum_le_sum (fun k _ => hb k),?_⟩
  · intro x
    let u (k) := a k * ⟪x,e k⟫
    let z := ∑ k, u k • e k
    have hv (i) : R v e a x i = ⟪z,v i⟫ := by
      simp only [R,z,u,sum_inner,real_inner_smul_left]
    have hu (k) : ⟪z,e k⟫ = u k := by
      simp [z,sum_inner,real_inner_smul_left,e.inner_eq_ite]
    simp only [hv,sq,← hA]
    rw [real_inner_comm z (A z),← sq]
    conv_lhs =>
      rhs
      unfold z
      rw [_root_.map_sum]
    rw [inner_sum,← e.sum_sq_inner_left,mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [map_smul,he,real_inner_smul_right,real_inner_smul_right,hu,← heq k]
    unfold u
    ring
  · intro h k
    have hall := (sum_eq_sum_iff_of_le (s := univ) (fun i _ => hb i)).mp
      (hsum.trans (le_antisymm (hsum ▸ sum_le_sum (fun i _ => hb i)) h))
    exact (tangent hq (ha k) (heq k)).2 (hall k (mem_univ _))

private def incidence (f : I → Fin n → ι) (q : ℝ) (c : I) (i : ι) : ℝ :=
  (if i ∈ univ.image (f c) then 1 else 0) - q

omit [Nonempty ι] in
private lemma incidence_sum (f : I → Fin n → ι) (hf : ∀ c, Function.Injective (f c))
    (q : ℝ) (c : I) (g : ι → ℝ) :
    ∑ i, incidence f q c i * g i = (∑ j, g (f c j)) - q * ∑ i, g i := by
  simp only [incidence,sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib,← mul_sum,
    ← sum_filter,filter_mem_eq_inter,univ_inter,sum_image (hf c).injOn]

omit [Nonempty ι] in
private lemma incidence_sq (f : I → Fin n → ι) (hf : ∀ c, Function.Injective (f c))
    (q : ℝ) (hm : q * (Fintype.card ι : ℝ) = n) (c : I) :
    ∑ i, incidence f q c i ^ 2 = n*(1-q) := by
  have hs := incidence_sum f hf q c (fun _ => 1)
  simp [hm] at hs
  simp only [sq,incidence_sum f hf q c (incidence f q c),hs,mul_zero,sub_zero]
  simp [incidence,mul_sub]

variable [Fintype I]

section Trace
variable [MeasurableSpace E] [BorelSpace E]

omit [Nonempty ι] in
private lemma mixed (hs : SupportedFan v B) (e : OrthonormalBasis (Fin n) ℝ E)
    (a : Fin n → ℝ) (q : ℝ) (f : I → Fin n → ι) (hf : ∀ c, Function.Injective (f c))
    (hf' : ∀ c i, v (f c i) = B c i)
    (y : I → E) (hy : ∀ c i, ⟪y c,v i⟫ ≤ 1) (he : ∀ c i, ⟪y c,B c i⟫ = 1) :
    ∑ c, weight (B c) * (∑ i, incidence f q c i * R v e a (y c) i) =
      (∑ c, weight (B c)) * ∑ k, a k := by
  have hu (c) : ∑ i, incidence f q c i * R v e a (y c) i =
      ∑ k, a k * (⟪y c,e k⟫ * ((∑ i, ⟪e k,B c i⟫) - q * ∑ i, ⟪e k,v i⟫)) := by
    simp only [R,mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun k _ => ?_
    have h := incidence_sum f hf q c (fun i => ⟪e k,v i⟫)
    simp only [hf'] at h
    simp only [← mul_sum,← h]
    rw [mul_sum,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    ring
  simp_rw [hu]
  simp only [mul_sum (s := (univ : Finset (Fin n)))]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun k _ => ?_
  have h := centroid hs e k (q * ∑ i, ⟪e k,v i⟫) y hy he
  calc
    _ = (∑ c, weight (B c) * (⟪y c,e k⟫ *
        ((∑ i, ⟪e k,B c i⟫) - q * ∑ i, ⟪e k,v i⟫))) * a k := by
      rw [sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [h]

/-- The variance estimate, retaining the entire squared error for equality. -/
private lemma trace_bound (hs : SupportedFan v B) (hc : UnitCapCover v r)
    (hr : r ≤ π) (hp : 0 < cos r) (e : OrthonormalBasis (Fin n) ℝ E)
    (a : Fin n → ℝ) (q : ℝ) (hq : 0 < q) (hm : q * (Fintype.card ι : ℝ) = n)
    (hR : ∀ x, ∑ i, R v e a x i ^ 2 = q * ‖x‖^2)
    (f : I → Fin n → ι) (hf : ∀ c, Function.Injective (f c)) (hf' : ∀ c i, v (f c i) = B c i)
    (y : I → E) (hy : ∀ c i, ⟪y c,v i⟫ ≤ 1) (he : ∀ c i, ⟪y c,B c i⟫ = 1)
    (K : ℝ) (hK : K = n*cos r^2) :
    ∑ c, weight (B c) * (∑ i, (incidence f q c i - K * R v e a (y c) i)^2) ≤
      (∑ c, weight (B c)) * (n*(1-q) + K*n*q - 2*K*(∑ k, a k)) := by
  let L := incidence f q
  let U (c : I) := R v e a (y c)
  have hg (c) : K^2 * (∑ i, U c i ^ 2) ≤ K*n*q := by
    obtain ⟨j,hj⟩ := hc.support hr (y c)
    have h : (cos r * ‖y c‖)^2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀
        (mul_nonneg hp.le (norm_nonneg _)) (hj.trans (hy c j)) 2
    unfold U
    rw [hR,hK]
    calc
      _ = (n^2*cos r^2*q)*(cos r * ‖y c‖)^2 := by ring
      _ ≤ _ := by
        apply (mul_le_of_le_one_right (by positivity) h).trans
        exact le_of_eq (by ring)
  have herr (c) : ∑ i, (L c i - K * U c i)^2 ≤
      (n*(1-q) + K*n*q) - 2*K*(∑ i, L c i * U c i) := by
    have h (i) : (L c i - K * U c i)^2 =
        (L c i)^2 + K^2 * (U c i)^2 - 2*K*(L c i * U c i) := by ring
    simp only [h,sum_sub_distrib,sum_add_distrib,← mul_sum]
    have hl : ∑ i, L c i ^ 2 = n*(1-q) := incidence_sq f hf q hm c
    linarith only [hl,hg c]
  apply (sum_le_sum (s := univ) (fun c _ => mul_le_mul_of_nonneg_left (herr c)
    (weight_pos (B c)).le)).trans
  have hmixed := mixed hs e a q f hf hf' y hy he
  change ∑ c, weight (B c) * (∑ i, L c i * U c i) = _ at hmixed
  simp only [mul_sub,sum_sub_distrib,← sum_mul]
  rw [show (∑ c, weight (B c) * (2*K*(∑ i, L c i * U c i))) =
      2*K*((∑ c, weight (B c)) * ∑ k, a k) by
    rw [← hmixed,mul_sum]
    exact sum_congr rfl fun _ _ => by ring]
  exact le_of_eq (by ring)

end Trace

omit [FiniteDimensional ℝ E] [Fintype ι] [Nonempty ι] [Fintype I] in
private lemma antipodal (hs : SupportedFan v B) (hc : UnitCapCover v r)
    (y : I → E) (hlo : ∀ c i, -1 ≤ ⟪y c,v i⟫) (he : ∀ c i, ⟪y c,B c i⟫ = 1)
    (i : ι) : ∃ j, v j = -v i := by
  obtain ⟨c,ha⟩ := hs.fan.complete (-v i)
  let a := (B c).equivFun (-v i)
  have hsum : ∑ j, a j • B c j = -v i := (B c).sum_equivFun _
  have h₁ : ∑ j, a j ≤ 1 := by
    have hu : ⟪y c,-v i⟫ ≤ 1 := by rw [inner_neg_right]; linarith only [hlo c i]
    rw [← hsum] at hu
    simpa only [inner_sum,real_inner_smul_right,he,mul_one] using hu
  have h₂ : ∑ j, a j * ⟪-v i,B c j⟫ = 1 := by
    have hu := congrArg (fun z => ⟪-v i,z⟫) hsum
    simpa only [inner_sum,real_inner_smul_right,real_inner_self_eq_norm_sq,norm_neg,hc.1,
      one_pow] using hu
  have hunit (j) : ‖B c j‖ = 1 := by obtain ⟨k,hk⟩ := hs.sites c j; rw [← hk,hc.1]
  have hle (j) : ⟪-v i,B c j⟫ ≤ 1 := by
    simpa only [norm_neg,hc.1,hunit,one_mul] using real_inner_le_norm (-v i) (B c j)
  have hle' (j) (_ : j ∈ univ) : a j * ⟪-v i,B c j⟫ ≤ a j :=
    mul_le_of_le_one_right (ha j) (hle j)
  have hsum' := le_antisymm (sum_le_sum hle') (h₂.symm ▸ h₁)
  have hex : ∃ j, 0 < a j := by
    by_contra! hn
    have hz := sum_nonpos (s := univ) fun j _ => hn j
    linarith only [hsum',h₂,hz]
  obtain ⟨j,hj⟩ := hex
  have hji := (sum_eq_sum_iff_of_le hle').mp hsum' j (mem_univ _)
  have hu := (mul_left_cancel₀ hj.ne' (hji.trans (mul_one (a j)).symm))
  obtain ⟨k,hk⟩ := hs.sites c j
  refine ⟨k,?_⟩
  have hz : ‖-v i - B c j‖^2 = 0 := by rw [norm_sub_sq_real,hu,norm_neg,hc.1,hunit]; norm_num
  exact hk.trans (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))).symm

omit [Nonempty ι] [FiniteDimensional ℝ E] [Fintype I] in
private lemma pairs (hs : SupportedFan v B) (hc : UnitCapCover v r)
    (hm : Fintype.card ι = 2*n) (hanti : ∀ i, ∃ j, v j = -v i)
    (ht : ∀ x, ∑ i, ⟪x,v i⟫^2 = 2*‖x‖^2) :
    ∃ e : Fin n × Bool ≃ ι, CrossPolytopeGram (v ∘ e) := by
  obtain ⟨c,_⟩ := hs.fan.complete 0
  obtain ⟨y,_,hy⟩ := hs.supporting c
  choose f hf using hs.sites c
  choose g hg using fun i => hanti (f i)
  let u : Fin n × Bool → ι := fun p => if p.2 then g p.1 else f p.1
  have hu : Function.Injective u := by
    rintro ⟨i,_|_⟩ ⟨j,_|_⟩ hij <;>
      have h := congrArg v hij <;> simp only [u,Bool.false_eq_true,ite_false,ite_true,hg,hf] at h
    · simp [(B c).injective h]
    · have h' := congrArg (fun z => ⟪y,z⟫) h
      norm_num [hy] at h'
    · have h' := congrArg (fun z => ⟪y,z⟫) h
      norm_num [hy] at h'
    · simp [(B c).injective (neg_injective h)]
  let e := Equiv.ofBijective u ((Fintype.bijective_iff_injective_and_card u).mpr
    ⟨hu,by simp [hm,mul_comm]⟩)
  have hunit (i) : ‖B c i‖ = 1 := by rw [← hf,hc.1]
  have ho (i j) : ⟪B c i,B c j⟫ = if i = j then 1 else 0 := by
    have h := ht (B c i)
    rw [← e.sum_comp, Fintype.sum_prod_type] at h
    simp only [e,Equiv.ofBijective_apply,u,Fintype.sum_bool,Bool.false_eq_true,ite_false,
      ite_true,hg,hf,inner_neg_right,neg_sq,hunit,one_pow,sum_add_distrib] at h
    have ha (l : Fin n) (_ : l ∈ univ) : (if i = l then 1 else 0) ≤ ⟪B c i,B c l⟫^2 := by
      split
      · subst l; rw [real_inner_self_eq_norm_sq,hunit,one_pow,one_pow]
      exact sq_nonneg _
    have he := (sum_eq_sum_iff_of_le ha).mp (by
      simp only [sum_ite_eq,mem_univ,ite_true]
      linarith only [h]) j (mem_univ _)
    split_ifs at he ⊢ with h'
    · subst j; rw [real_inner_self_eq_norm_sq,hunit,one_pow]
    exact sq_eq_zero_iff.mp he.symm
  refine ⟨e,?_⟩
  rintro ⟨i,_|_⟩ ⟨j,_|_⟩ <;> by_cases hij : i = j <;>
    simp [e,u,hg,hf,ho,hij,hunit]

private lemma estimate (hs : SupportedFan v B) (hc : UnitCapCover v r)
    (hd : finrank ℝ E = n) (hn : 0 < n) (hr : r ≤ π) (hp : 0 < cos r)
    (K : ℝ) (hK : K = n*cos r^2) :
    (n:ℝ)+n*K ≤ Fintype.card ι ∧ (K = 1 → Fintype.card ι = 2*n →
      ∃ e : Fin n × Bool ≃ ι, CrossPolytopeGram (v ∘ e)) := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  have hI : Nonempty I := (hs.fan.complete 0).nonempty
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hn
  have hm₀ : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  let q := (n:ℝ) / Fintype.card ι
  have hq : 0 < q := div_pos hn₀ hm₀
  have hm : q * (Fintype.card ι : ℝ) = n := div_mul_cancel₀ _ hm₀.ne'
  have hk : 0 < K := by rw [hK]; positivity
  obtain ⟨e,a,hR,ha,hflat⟩ := frame hc hd hr hp hq hm
  choose f hf using hs.sites
  have hinj (c) : Function.Injective (f c) := by
    intro i j h
    exact (B c).injective (by rw [← hf,← hf,h])
  choose y hy he using hs.supporting
  have h := trace_bound hs hc hr hp e a q hq hm hR f hinj hf y hy he K hK
  let W := ∑ c, weight (B c)
  have hw : 0 < W := sum_pos (fun _ _ => weight_pos _) univ_nonempty
  let err (c : I) (i : ι) := incidence f q c i - K * R v e a (y c) i
  have herr (c) (_ : c ∈ univ) : 0 ≤ weight (B c) * ∑ i, err c i ^ 2 :=
    mul_nonneg (weight_pos _).le (sum_nonneg (fun _ _ => sq_nonneg _))
  have hbudget := nonneg_of_mul_nonneg_right ((sum_nonneg herr).trans h) hw
  constructor
  · apply le_of_mul_le_mul_left _ hq
    rw [hm]
    linarith only [hbudget,mul_le_mul_of_nonneg_left ha hk.le]
  intro h₁ h₂
  have hhalf : q = 1/2 := by
    have hm' : (Fintype.card ι : ℝ) = 2*n := by exact_mod_cast h₂
    unfold q
    rw [hm']
    field_simp
  have hsum : (∑ k, a k) ≤ n*q := by
    rw [h₁,hhalf] at hbudget
    rw [hhalf]
    linarith only [hbudget]
  have hzero : n*(1-q) + K*n*q - 2*K*(∑ k, a k) = 0 := by
    rw [le_antisymm hsum ha,h₁,hhalf]; ring
  rw [hzero,mul_zero] at h
  have hvan (c i) : incidence f q c i = K * R v e a (y c) i := by
    have hh := (sum_eq_zero_iff_of_nonneg herr).mp (le_antisymm h (sum_nonneg herr)) c (mem_univ _)
    have hh' := (mul_eq_zero.mp hh).resolve_left (weight_pos _).ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg
      (fun i _ => sq_nonneg (err c i))).mp hh' i (mem_univ _)))
  have hform (x : E) (i : ι) : R v e a x i = q * ⟪x,v i⟫ := by
    simp only [R,hflat hsum,mul_assoc,← mul_sum,e.sum_inner_mul_inner]
  have hlo (c i) : -1 ≤ ⟪y c,v i⟫ := by
    have hv := hvan c i
    rw [incidence,hform,h₁,hhalf] at hv
    split at hv <;> linarith
  apply pairs hs hc h₂ (antipodal hs hc y hlo he)
  intro x
  have hr' := hR x
  simp only [hform,mul_pow,← mul_sum,hhalf] at hr'
  linarith only [hr']

end SiteCount

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] [Nonempty ι] {n : ℕ} {v : ι → E} {r : ℝ}
open Module Real

/-- Schejter's bound on the number of equal caps, including repeated sites.
No lower or upper cutoff on the cap parameter is needed. -/
theorem UnitCapCover.site_count (hc : UnitCapCover v r) (hd : finrank ℝ E = n)
    (hn : 0 < n) (hr : r ∈ Set.Ioo 0 (π/2)) :
    (n:ℝ) + n * capParameter n r ≤ Fintype.card ι ∧
    (capParameter n r = 1 → Fintype.card ι = 2*n →
      ∃ e : Fin n × Bool ≃ ι, CrossPolytopeGram (v ∘ e)) := by
  have hr' : r ≤ π := by linarith [hr.2,Real.pi_pos]
  have hp := Real.cos_pos_of_mem_Ioo (show r ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith [hr.1,Real.pi_pos],hr.2⟩)
  obtain ⟨_,_,hs⟩ := hc.exists_supported_fan hr' hp hd hn
  exact SiteCount.estimate hs hc hd hn hr' hp (capParameter n r) rfl

end SphericalCovering
