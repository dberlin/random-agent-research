module

public import AngularEnergy
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

/-! Prékopa–Leindler for positive continuous densities on a closed orthant.
Transport on a compact interval avoids tail regularity hypotheses. Fubini then
allows induction on compact boxes, followed by exhaustion of the orthant. -/

namespace SphericalCovering.AngularLoss

open MeasureTheory Set Filter Function
open scoped Topology

noncomputable section

namespace Prekopa

private def primitive (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ u in (0 : ℝ)..x, f u

private theorem primitive_zero (f : ℝ → ℝ) : primitive f 0 = 0 := by simp [primitive]

private theorem primitive_strict {f : ℝ → ℝ} (hf : Continuous f) (hf' : ∀ x, 0 < f x) :
    StrictMono (primitive f) := by
  apply strictMono_of_deriv_pos
  intro x
  rw [show deriv (primitive f) x = f x from (hf.integral_hasStrictDerivAt 0 x).hasDerivAt.deriv]
  exact hf' x

/-- Invert the normalized cumulative integral. The global primitive need not be
surjective: on the relevant range the local inverse equals the chosen inverse. -/
private theorem quantile {R : ℝ} (hR : 0 < R) {f : ℝ → ℝ} (hf : Continuous f)
    (hf' : ∀ x, 0 < f x) :
    ∃ q : ℝ → ℝ, q 0 = 0 ∧ q 1 = R ∧ ∀ p ∈ Icc (0 : ℝ) 1,
      0 ≤ q p ∧ HasDerivAt q (primitive f R / f (q p)) p := by
  let F := primitive f
  have hm : StrictMono F := primitive_strict hf hf'
  have hzero : F 0 = 0 := primitive_zero f
  have hpos : 0 < F R := hzero ▸ hm hR
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun x =>
    (hf.integral_hasStrictDerivAt 0 x).hasDerivAt.continuousAt
  have hinv (x : ℝ) : HasDerivAt (invFun F) (f x)⁻¹ (F x) := by
    have hD : HasStrictDerivAt F (f x) x := hf.integral_hasStrictDerivAt 0 x
    apply (hD.to_localInverse (hf' x).ne').hasDerivAt.congr_of_eventuallyEq
    filter_upwards [hD.eventually_right_inverse (hf' x).ne'] with y hy
    exact hm.injective ((invFun_eq ⟨_, hy⟩).trans hy.symm)
  let q := fun p => invFun F (p * F R)
  have hleft := leftInverse_invFun hm.injective
  refine ⟨q, ?_, ?_, ?_⟩
  · change invFun F (0 * F R) = 0
    rw [zero_mul]
    simpa only [hzero] using hleft 0
  · change invFun F (1 * F R) = R
    rw [one_mul, hleft R]
  intro p hp
  have hp' : p * F R ∈ Icc (F 0) (F R) := by
    rw [hzero]
    exact ⟨mul_nonneg hp.1 hpos.le, mul_le_of_le_one_left hpos.le hp.2⟩
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc hR.le hc.continuousOn hp'
  have heq : q p = x := by change invFun F (p * F R) = x; rw [← he, hleft x]
  refine ⟨heq.symm ▸ hx.1, ?_⟩
  have hi := hinv x
  rw [he] at hi
  have hd := hi.comp p ((hasDerivAt_id' p).mul_const (F R))
  rw [heq, div_eq_inv_mul]
  simpa only [one_mul] using! hd

/-- The derivative of the transported target mass dominates the geometric mean
of the two total masses, by the weighted arithmetic-geometric mean inequality. -/
private theorem transport_bound {a b A B c t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hA : 0 < A) (hB : 0 < B) (ht : 0 < t) (ht' : t < 1)
    (hc : a ^ (1 - t) * b ^ t ≤ c) :
    A ^ (1 - t) * B ^ t ≤ c * ((1 - t) * (A / a) + t * (B / b)) := by
  have h := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr ht'.le) ht.le
    (div_pos hA ha).le (div_pos hB hb).le (sub_add_cancel 1 t)
  calc
    _ = (a ^ (1 - t) * b ^ t) * ((A / a) ^ (1 - t) * (B / b) ^ t) := by
      rw [Real.div_rpow hA.le ha.le, Real.div_rpow hB.le hb.le]
      have h₁ := (Real.rpow_pos_of_pos ha (1 - t)).ne'
      have h₂ := (Real.rpow_pos_of_pos hb t).ne'
      field_simp
    _ ≤ _ := mul_le_mul hc h (by positivity) ((by positivity : 0 ≤ a ^ (1 - t) * b ^ t).trans hc)

private theorem interval {R t : ℝ} (hR : 0 < R) (ht : 0 < t) (ht' : t < 1)
    {f g h : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hf' : ∀ x, 0 < f x) (hg' : ∀ x, 0 < g x)
    (hfg : ∀ x y, 0 ≤ x → 0 ≤ y → f x ^ (1 - t) * g y ^ t ≤ h ((1 - t) * x + t * y)) :
    (∫ x in Icc 0 R, f x) ^ (1 - t) * (∫ x in Icc 0 R, g x) ^ t ≤ ∫ x in Icc 0 R, h x := by
  obtain ⟨u, hu₀, hu₁, hu⟩ := quantile hR hf hf'
  obtain ⟨v, hv₀, hv₁, hv⟩ := quantile hR hg hg'
  let m := fun p => (1 - t) * u p + t * v p
  let H := primitive h ∘ m
  let D := fun p => h (m p) * ((1 - t) * (primitive f R / f (u p)) + t * (primitive g R / g (v p)))
  have hd (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) : HasDerivAt H (D p) p := by
    have hm := ((hu p hp).2.const_mul (1 - t)).add ((hv p hp).2.const_mul t)
    exact (hh.integral_hasStrictDerivAt 0 (m p)).hasDerivAt.comp p hm
  have hc : ContinuousOn H (Icc 0 1) := fun p hp => (hd p hp).continuousAt.continuousWithinAt
  obtain ⟨p, hp, he⟩ := exists_hasDerivAt_eq_slope H D zero_lt_one hc
    (fun p hp => hd p (Ioo_subset_Icc_self hp))
  have hp' := Ioo_subset_Icc_self hp
  have h₀ : H 0 = 0 := by simp [H, m, hu₀, hv₀, primitive_zero]
  have h₁ : H 1 = primitive h R := by
    simp only [H, comp_apply, m, hu₁, hv₁, ← add_mul, sub_add_cancel, one_mul]
  rw [h₀, h₁, sub_zero, sub_zero, div_one] at he
  have hpos {k : ℝ → ℝ} (hk : Continuous k) (hk' : ∀ x, 0 < k x) : 0 < primitive k R := by
    simpa only [primitive_zero] using primitive_strict hk hk' hR
  have hbound := transport_bound (hf' (u p)) (hg' (v p)) (hpos hf hf') (hpos hg hg') ht ht'
    (hfg _ _ (hu p hp').1 (hv p hp').1)
  simpa only [primitive, intervalIntegral.integral_of_le hR.le, integral_Icc_eq_integral_Ioc]
    using hbound.trans_eq he

private def box (ι : Type*) (R : ℝ) : Set (ι → ℝ) := Icc 0 (fun _ => R)

private theorem box_pos {ι : Type*} [Fintype ι] {R : ℝ} (hR : 0 < R)
    {f : (ι → ℝ) → ℝ} (hf : Continuous f) (hp : ∀ x, 0 < f x) :
    0 < ∫ x in box ι R, f x := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae (s := box ι R) (f := f)
    (Eventually.of_forall (fun x => (hp x).le))
    (hf.continuousOn.integrableOn_compact isCompact_Icc)).mpr
  have hs : support f = univ := eq_univ_of_forall fun x => (hp x).ne'
  rw [hs, univ_inter, box, Real.volume_Icc_pi]
  apply pos_iff_ne_zero.mpr
  exact Finset.prod_ne_zero_iff.mpr fun _ _ => (ENNReal.ofReal_pos.mpr (by simpa using hR)).ne'

section Slices

variable {n : ℕ} {R : ℝ}

private def join (z : ℝ × (Fin n → ℝ)) : Fin (n + 1) → ℝ := Fin.cons z.1 z.2

private theorem continuous_join : Continuous (join (n := n)) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => simpa only [join, Fin.cons_zero] using
      (continuous_fst : Continuous (fun z : ℝ × (Fin n → ℝ) => z.1))
  | succ j => simpa only [join, Fin.cons_succ, comp_def] using
      ((continuous_apply j).comp (continuous_snd :
        Continuous (fun z : ℝ × (Fin n → ℝ) => z.2)))

private theorem join_nonneg {s : ℝ} {x : Fin n → ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) :
    0 ≤ join (s, x) := by
  intro i
  cases i using Fin.cases with
  | zero => simpa [join] using hs
  | succ j => simpa [join] using hx j

private theorem join_mix (s u t : ℝ) (x y : Fin n → ℝ) :
    (1 - t) • join (s, x) + t • join (u, y) =
      join ((1 - t) * s + t * u, (1 - t) • x + t • y) := by
  ext i
  cases i using Fin.cases <;> simp [join]

private def marginal (R : ℝ) (f : (Fin (n + 1) → ℝ) → ℝ) (s : ℝ) : ℝ :=
  ∫ x in box (Fin n) R, f (join (s, x))

private theorem marginal_continuous {f : (Fin (n + 1) → ℝ) → ℝ} (hf : Continuous f) :
    Continuous (marginal R f) :=
  continuous_parametric_integral_of_continuous
    (f := fun s x => f (join (s, x))) (hf.comp continuous_join) isCompact_Icc

private theorem slices {f : (Fin (n + 1) → ℝ) → ℝ} (hf : Continuous f) :
    (∫ x in box (Fin (n + 1)) R, f x) = ∫ s in Icc 0 R, marginal R f s := by
  have hm := (volume_preserving_piFinSuccAbove (n := n) (fun _ => ℝ) 0).symm
  have hjoin : ⇑(MeasurableEquiv.piFinSuccAbove (n := n) (fun _ => ℝ) 0).symm = join := by
    rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
    exact funext fun z => Fin.insertNth_zero' z.1 z.2
  have he : join ⁻¹' box (Fin (n + 1)) R = Icc 0 R ×ˢ box (Fin n) R := by
    ext z
    simp only [mem_preimage, box, mem_Icc, Pi.le_def, Pi.zero_apply, Fin.forall_fin_succ,
      join, Fin.cons_zero, Fin.cons_succ, mem_prod]
    exact and_and_and_comm
  have hi : IntegrableOn (f ∘ join) (Icc 0 R ×ˢ box (Fin n) R) (volume.prod volume) :=
    (hf.comp continuous_join).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [← hm.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _) f, hjoin, he]
  exact setIntegral_prod (f ∘ join) hi

private theorem box_fin {t : ℝ} (hR : 0 < R) (ht : 0 < t) (ht' : t < 1)
    {f g h : (Fin n → ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hf' : ∀ x, 0 < f x) (hg' : ∀ x, 0 < g x) (hh' : ∀ x, 0 < h x)
    (hfg : ∀ x y, 0 ≤ x → 0 ≤ y → f x ^ (1 - t) * g y ^ t ≤ h ((1 - t) • x + t • y)) :
    (∫ x in box (Fin n) R, f x) ^ (1 - t) * (∫ x in box (Fin n) R, g x) ^ t ≤
      ∫ x in box (Fin n) R, h x := by
  induction n with
  | zero =>
    classical
    have hzero : (0 : Fin 0 → ℝ) ∈ box (Fin 0) R := ⟨le_rfl, fun _ => hR.le⟩
    rw [Measure.volume_pi_eq_dirac (0 : Fin 0 → ℝ)]
    simpa only [setIntegral_dirac, ite_eq_left hzero, smul_zero, add_zero] using
      hfg 0 0 le_rfl le_rfl
  | succ n ih =>
    have hsec (s : ℝ) : Continuous (fun x : Fin n → ℝ => join (s, x)) :=
      continuous_join.comp (continuous_const.prodMk continuous_id)
    rw [slices hf, slices hg, slices hh]
    refine interval hR ht ht' (marginal_continuous hf) (marginal_continuous hg)
      (marginal_continuous hh) (fun s => box_pos hR (hf.comp (hsec s)) fun _ => hf' _)
      (fun u => box_pos hR (hg.comp (hsec u)) fun _ => hg' _) ?_
    intro s u hs hu
    refine ih (hf.comp (hsec s)) (hg.comp (hsec u)) (hh.comp (hsec ((1 - t) * s + t * u)))
      (fun _ => hf' _) (fun _ => hg' _) (fun _ => hh' _) ?_
    intro x y hx hy
    simpa only [comp_apply, join_mix] using
      hfg _ _ (join_nonneg hs hx) (join_nonneg hu hy)

end Slices

variable {ι : Type*} [Fintype ι]

private theorem box_integral (e : ι ≃ Fin (Fintype.card ι)) (R : ℝ) (f : (ι → ℝ) → ℝ) :
    (∫ x in box ι R, f x) = ∫ y in box (Fin (Fintype.card ι)) R, f (y ∘ e) := by
  have hm := (volume_measurePreserving_piCongrLeft (fun _ => ℝ) e).symm
  have he : ⇑(MeasurableEquiv.piCongrLeft (fun _ => ℝ) e).symm =
      fun y => y ∘ e := by
    ext y i
    exact Equiv.piCongrLeft_symm_apply _ e y i
  have hp : (fun y => y ∘ e) ⁻¹' box ι R = box (Fin (Fintype.card ι)) R := by
    ext y
    simp only [mem_preimage, box, mem_Icc, Pi.le_def, Pi.zero_apply, comp_apply,
      e.surjective.forall]
  rw [← hm.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _) f, he, hp]

private theorem box_limit {f : (ι → ℝ) → ℝ} (hf : Integrable f (orthant ι)) :
    Tendsto (fun R : ℝ => ∫ x in box ι R, f x) atTop (𝓝 (∫ x, f x ∂orthant ι)) := by
  have hu : (⋃ R : ℝ, box ι R) = Ici 0 := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨_, h, _⟩
      exact h
    · intro h
      obtain ⟨M, hM⟩ := (finite_range x).bddAbove
      exact ⟨M, h, fun i => hM (mem_range_self i)⟩
  have hi : IntegrableOn f (⋃ R : ℝ, box ι R) volume := by rw [hu]; exact hf
  have h := tendsto_setIntegral_of_monotone (s := box ι) (fun _ => measurableSet_Icc)
    (fun _ _ h => Icc_subset_Icc_right (fun _ => h)) hi
  rw [hu] at h
  exact h

end Prekopa

open Prekopa

/-- Prékopa–Leindler on the orthant for positive continuous integrable densities.
No integrability or decay assumption is needed on individual slices. -/
theorem orthant_prekopa_leindler (ι : Type*) [Fintype ι] (f g h : (ι → ℝ) → ℝ) (t : ℝ)
    (ht : 0 < t) (ht' : t < 1) (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hf' : ∀ x, 0 < f x) (hg' : ∀ x, 0 < g x) (hh' : ∀ x, 0 < h x)
    (hfi : Integrable f (orthant ι)) (hgi : Integrable g (orthant ι)) (hhi : Integrable h (orthant ι))
    (hfg : ∀ x y, 0 ≤ x → 0 ≤ y → f x ^ (1 - t) * g y ^ t ≤ h ((1 - t) • x + t • y)) :
    (∫ x, f x ∂orthant ι) ^ (1 - t) * (∫ x, g x ∂orthant ι) ^ t ≤ ∫ x, h x ∂orthant ι := by
  have hF := ((Real.continuous_rpow_const (sub_nonneg.mpr ht'.le)).tendsto _).comp (box_limit hfi)
  have hG := ((Real.continuous_rpow_const ht.le).tendsto _).comp (box_limit hgi)
  apply le_of_tendsto_of_tendsto (hF.mul hG) (box_limit hhi)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  let e := Fintype.equivFin ι
  have hc : Continuous (fun y : Fin (Fintype.card ι) → ℝ => y ∘ e) :=
    continuous_pi fun i => continuous_apply (e i)
  simp only [comp_apply, box_integral e R f, box_integral e R g, box_integral e R h]
  exact box_fin hR ht ht' (hf.comp hc) (hg.comp hc) (hh.comp hc)
    (fun _ => hf' _) (fun _ => hg' _) (fun _ => hh' _)
    (fun x y hx hy => hfg (x ∘ e) (y ∘ e) (fun i => hx (e i)) (fun i => hy (e i)))

end
end SphericalCovering.AngularLoss
