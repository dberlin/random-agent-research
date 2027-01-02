module

public import DifferenceMoments
public import SymmetricTails
public import TailMoments
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

/-!
# Scalar log-concave moments for chamber energies

Apply Prékopa–Leindler to the projected law, symmetrize, and integrate
its tail inequality. The fourth-moment estimate needs no centering.
-/

namespace SphericalCovering.AngularLoss

open Finset MeasureTheory Module

noncomputable section

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {X : α → ℝ}

private theorem map_prob [IsProbabilityMeasure μ] (hX : Measurable X) :
    IsProbabilityMeasure (μ.map X) := by
  constructor
  rw [Measure.map_apply hX MeasurableSet.univ, Set.preimage_univ, measure_univ]

private theorem PLTest.bound {f : ℝ → ℝ} (hf : PLTest f) (x : ℝ) : ‖f x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_pos (hf.pos x)]
  exact hf.upper x

private theorem PLTest.avg [IsProbabilityMeasure μ] (hX : Measurable X)
    {f : ℝ → ℝ} (hf : PLTest f) : PLTest (fun u => ∫ y, f (u - X y) ∂μ) := by
  have hm (u : ℝ) := (hf.cont.measurable.comp (measurable_const.sub hX :
    Measurable (fun y => u - X y))).aestronglyMeasurable (μ := μ)
  have hi (u : ℝ) : Integrable (fun y => f (u - X y)) μ :=
    Integrable.of_bound (hm u) 1 (Filter.Eventually.of_forall fun _ => hf.bound _)
  constructor
  · exact continuous_of_dominated (bound := fun _ => (1 : ℝ)) hm
      (fun _ => Filter.Eventually.of_forall fun _ => hf.bound _) (integrable_const _)
      (Filter.Eventually.of_forall fun _ => hf.cont.comp (continuous_id.sub continuous_const))
  · intro u
    apply (integral_pos_iff_support_of_nonneg (fun y => (hf.pos _).le) (hi u)).mpr
    have he : Function.support (fun y => f (u - X y)) = Set.univ :=
      Set.eq_univ_of_forall fun _ => (hf.pos _).ne'
    rw [he, measure_univ]
    exact zero_lt_one
  · intro u
    simpa using integral_mono (hi u) (integrable_const (1 : ℝ)) (fun _ => hf.upper _)

private def diff (X : α → ℝ) (z : α × α) := X z.1 - X z.2

private theorem diff_meas (hX : Measurable X) : Measurable (diff X) :=
  (hX.comp measurable_fst).sub (hX.comp measurable_snd)

private theorem diff_integral [IsProbabilityMeasure μ] (hX : Measurable X)
    {f : ℝ → ℝ} (hf : Continuous f) (hi : Integrable f ((μ.prod μ).map (diff X))) :
    (∫ z, f z ∂(μ.prod μ).map (diff X)) = ∫ x, ∫ y, f (X x - X y) ∂μ ∂μ := by
  rw [integral_map (diff_meas hX).aemeasurable hf.aestronglyMeasurable]
  exact integral_prod _ ((integrable_map_measure hf.aestronglyMeasurable
    (diff_meas hX).aemeasurable).mp hi)

/-- Tensorization along the difference of independent copies. -/
private theorem scalarLogConcave_diff [IsProbabilityMeasure μ] (hX : Measurable X)
    (h : ScalarLogConcave (μ.map X)) : ScalarLogConcave ((μ.prod μ).map (diff X)) := by
  have := map_prob (μ := μ.prod μ) (diff_meas hX)
  have he (f : ℝ → ℝ) (hf : PLTest f) :
      (∫ z, f z ∂(μ.prod μ).map (diff X)) = ∫ u, ∫ y, f (u - X y) ∂μ ∂μ.map X := by
    rw [diff_integral hX hf.cont (Integrable.of_bound hf.cont.aestronglyMeasurable 1
      (Filter.Eventually.of_forall hf.bound)),
      integral_map hX.aemeasurable (hf.avg hX).cont.aestronglyMeasurable]
  intro f g k t ht ht' hf hg hk hfg
  rw [he f hf, he g hg, he k hk]
  apply h _ _ _ t ht ht' (hf.avg hX) (hg.avg hX) (hk.avg hX)
  intro u v
  have tr (a : ℝ) (p : ℝ → ℝ) (hp : PLTest p) : PLTest (fun y => p (a-y)) :=
    ⟨hp.cont.comp (continuous_const.sub continuous_id), fun _ => hp.pos _, fun _ => hp.upper _⟩
  have hi := h _ _ _ t ht ht' (tr u f hf) (tr v g hg) (tr ((1-t)*u + t*v) k hk)
    (fun x y => by
      rw [show (1-t)*u + t*v - ((1-t)*x + t*y) = (1-t)*(u-x) + t*(v-y) by ring]
      exact hfg _ _)
  rwa [integral_map hX.aemeasurable (tr u f hf).cont.aestronglyMeasurable,
    integral_map hX.aemeasurable (tr v g hg).cont.aestronglyMeasurable,
    integral_map hX.aemeasurable (tr _ k hk).cont.aestronglyMeasurable] at hi

private theorem diff_symmetric [IsProbabilityMeasure μ] (hX : Measurable X) :
    ((μ.prod μ).map (diff X)).map (fun x => -x) = (μ.prod μ).map (diff X) := by
  rw [Measure.map_map measurable_neg (diff_meas hX),
    show (fun x : ℝ => -x) ∘ diff X = diff X ∘ Prod.swap by ext z; simp [diff],
    ← Measure.map_map (diff_meas hX) measurable_swap, Measure.prod_swap]

private theorem diff_moment [IsProbabilityMeasure μ]
    (hX : Measurable X) (h : ScalarLogConcave (μ.map X)) :
    (∫ x, ∫ y, (X x - X y)^2 ∂μ ∂μ) ≤ 2 * (∫ x, ∫ y, |X x - X y| ∂μ ∂μ)^2 := by
  let ν := (μ.prod μ).map (diff X)
  have : IsProbabilityMeasure ν := map_prob (diff_meas hX)
  have hm := moments_of_tail ν (symmetric_tails ν (scalarLogConcave_diff hX h) (diff_symmetric hX))
  obtain ⟨hi, h₂⟩ := hm 2 (by decide)
  have hi₁ := (hm 1 le_rfl).1
  norm_num [sq_abs, Nat.factorial] at hi hi₁ h₂
  unfold ν at h₂
  rwa [diff_integral (f := fun x => x^2) hX (continuous_id.pow 2) hi,
    diff_integral (f := fun x => |x|) hX continuous_id.abs hi₁] at h₂

theorem scalar_fourth [IsProbabilityMeasure μ]
    (hX : Measurable X) (h : ScalarLogConcave (μ.map X)) :
    Integrable (fun w => X w ^ 4) μ ∧ (∫ w, X w ^ 4 ∂μ) ≤ 12 * (∫ w, X w ^ 2 ∂μ)^2 := by
  let ν := (μ.prod μ).map (diff X)
  have : IsProbabilityMeasure ν := map_prob (diff_meas hX)
  have ht := symmetric_tails ν (scalarLogConcave_diff hX h) (diff_symmetric hX)
  obtain ⟨h₄, hdiff⟩ := fourth_of_tail ν ht
  have h₂ := (moments_of_tail ν ht 2 (by decide)).1
  have habs (x : ℝ) : |x|^4 = x^4 := by rw [show 4 = 2*2 from rfl, pow_mul, sq_abs, ← pow_mul]
  simp only [habs, sq_abs] at h₄ hdiff h₂
  unfold ν at hdiff
  rw [diff_integral (f := fun x => x^4) hX (continuous_id.pow 4) h₄,
    diff_integral (f := fun x => x^2) hX (continuous_id.pow 2) h₂] at hdiff
  obtain ⟨hi, hb⟩ := fourth_of_difference hX
    ((integrable_map_measure (continuous_id.pow 4).aestronglyMeasurable
      (diff_meas hX).aemeasurable).mp h₄) hdiff
  have hs : 0 ≤ ∫ x, X x ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  exact ⟨hi, hb.trans (sub_le_self _ (by positivity))⟩

variable {ι : Type*} [Fintype ι] {D A : Operator ι} {d a K E : ℝ} {ρ : (ι → ℝ) → ℝ}

/-- Probability measure obtained by tilting Lebesgue measure on the orthant. -/
def tilted (ρ : (ι → ℝ) → ℝ) := (orthant ι).withDensity fun x => ENNReal.ofReal (ρ x)

private theorem Law.expect (h : Law ρ D E) (f : (ι → ℝ) → ℝ) :
    (∫ w, f w ∂tilted ρ) = ∫ w, f w * ρ w ∂orthant ι := by
  rw [tilted, integral_withDensity_eq_integral_toReal_smul h.cont.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (h.pos _).le, smul_eq_mul, mul_comm]

private theorem Law.tilted_prob (h : Law ρ D E) : IsProbabilityMeasure (tilted ρ) := by
  apply isProbabilityMeasure_iff_real.mpr
  simpa [integral_const, h.prob] using h.expect (fun _ => 1)

private theorem Law.tilted_integrable (h : Law ρ D E) (f : (ι → ℝ) → ℝ) :
    Integrable f (tilted ρ) ↔ Integrable (fun w => f w * ρ w) (orthant ι) := by
  rw [tilted, integrable_withDensity_iff h.cont.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (h.pos _).le]

private theorem gram_logconcave (hm : Signed (gram A d a) K) (hK : 0 < K)
    (hn : 0 < (Fintype.card ι : ℝ)) (x y : ι → ℝ) (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    let ρ := density (gram A d a) K
    ρ x ^ (1-t) * ρ y ^ t ≤ ρ ((1-t) • x + t • y) := by
  let G := gram A d a
  let Q (w : ι → ℝ) := ∑ i, w i * G w i
  have hq : 0 ≤ Q (y-x) := nonneg_of_mul_nonneg_right
    ((mul_nonneg hK.le (sq_nonneg _)).trans (hm (y-x))) hn
  have he : Q ((1-t) • x + t • y) = (1-t)*Q x + t*Q y - t*(1-t)*Q (y-x) := by
    have hc (i : ι) : G ((1-t) • x + t • y) i = (1-t)*G x i + t*G y i := by
      simp only [G, gram, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        sum_add_distrib, ← Finset.mul_sum]
      ring
    have hs (i : ι) : G (y-x) i = G y i - G x i := by
      simp only [G, gram, map_sub, Pi.sub_apply, sum_sub_distrib]
      ring
    simp only [Q, hc, hs, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
      Finset.mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hp := mass_pos hm (gram_continuous A d a) hK hn
  let ρ := density G K
  have hpos (w) : 0 < ρ w := div_pos (Real.exp_pos _) hp
  have hl (w) : Real.log (ρ w) = -Q w / (2*K) - Real.log (mass G K) := by
    unfold ρ density weight
    rw [Real.log_div (Real.exp_pos _).ne' hp.ne', Real.log_exp]
  change ρ x ^ (1-t) * ρ y ^ t ≤ ρ _
  rw [Real.rpow_def_of_pos (hpos x), Real.rpow_def_of_pos (hpos y), ← Real.exp_add]
  refine le_trans (Real.exp_le_exp.mpr ?_) (Real.exp_log (hpos _)).le
  rw [hl, hl, hl, he]
  field_simp
  linarith only [mul_nonneg (mul_nonneg ht.le (sub_nonneg.mpr ht'.le)) hq]

/-- Log-concavity of every scalar coordinate of an arbitrary linear image,
including zero rows, under either the deformed or the reference law. -/
theorem gram_projection (hm : Signed (gram A d a) K) (hK : 0 < K)
    (hn : 0 < (Fintype.card ι : ℝ)) (D : Operator ι) (i : ι) :
    ScalarLogConcave ((tilted (density (gram A d a) K)).map (fun w => D w i)) := by
  let ρ := density (gram A d a) K
  let X := fun w => D w i
  have law := density_law hm (gram_continuous A d a) hK hn D
  have := law.tilted_prob
  have hc : Continuous X := (continuous_apply i).comp D.continuous_of_finiteDimensional
  let F := fun (f : ℝ → ℝ) w => f (X w) * ρ w
  have cont (f) (hf : PLTest f) : Continuous (F f) := (hf.cont.comp hc).mul law.cont
  have pos (f) (hf : PLTest f) (w) : 0 < F f w := mul_pos (hf.pos _) (law.pos _)
  have integ (f) (hf : PLTest f) : Integrable (F f) (orthant ι) :=
    (law.tilted_integrable (fun w => f (X w))).mp (Integrable.of_bound
      (hf.cont.comp hc).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun _ => hf.bound _))
  have he (f) (hf : PLTest f) : (∫ x, f x ∂(tilted ρ).map X) = ∫ w, F f w ∂orthant ι := by
    rw [integral_map hc.measurable.aemeasurable hf.cont.aestronglyMeasurable, law.expect]
  intro f g k t ht ht' hf hg hk hfg
  rw [he f hf, he g hg, he k hk]
  apply orthant_prekopa_leindler ι _ _ _ t ht ht' (cont f hf) (cont g hg) (cont k hk)
    (pos f hf) (pos g hg) (pos k hk) (integ f hf) (integ g hg) (integ k hk)
  intro x y _ _
  unfold F
  rw [Real.mul_rpow (hf.pos _).le (law.pos _).le, Real.mul_rpow (hg.pos _).le (law.pos _).le,
    mul_mul_mul_comm, show X ((1-t) • x + t • y) = (1-t)*X x + t*X y by
      simp [X, map_add, map_smul]]
  exact mul_le_mul (hfg _ _) (gram_logconcave hm hK hn x y t ht ht')
    (mul_nonneg (Real.rpow_nonneg (law.pos _).le _) (Real.rpow_nonneg (law.pos _).le _))
    (hk.pos _).le

private theorem vector_fourth [IsProbabilityMeasure μ] (X : ι → α → ℝ)
    (hx : ∀ i, Measurable (X i)) (hl : ∀ i, ScalarLogConcave (μ.map (X i))) :
    Integrable (fun w => (∑ i, (X i w)^2)^2) μ ∧
    (∫ w, (∑ i, (X i w)^2)^2 ∂μ) ≤ 12 * (∫ w, ∑ i, (X i w)^2 ∂μ)^2 := by
  let Y := fun i w => (X i w)^2
  let S := fun w => ∑ i, Y i w
  have hm (i) := scalar_fourth (hx i) (hl i)
  have hp (i) : MemLp (Y i) 2 μ := by
    apply (memLp_two_iff_integrable_sq ((hx i).pow_const 2).aestronglyMeasurable).mpr
    simpa only [Y, ← pow_mul] using (hm i).1
  have hs : MemLp S 2 μ := memLp_finsetSum univ fun i _ => hp i
  refine ⟨(memLp_two_iff_integrable_sq hs.aestronglyMeasurable).mp hs, ?_⟩
  let V := ∫ w, S w ^ 2 ∂μ
  have hv : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
  have hcross (i) : (∫ w, Y i w * S w ∂μ) ≤
      (∫ w, Y i w ∂μ) * (Real.sqrt 12 * Real.sqrt V) := by
    have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) (f := Y i) (g := S)
      Real.HolderConjugate.two_two (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall fun _ => sum_nonneg fun _ _ => sq_nonneg _)
      (by simpa using hp i) (by simpa using hs)
    simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hcs
    have hb : (∫ w, (Y i w)^2 ∂μ) ≤ 12 * (∫ w, Y i w ∂μ)^2 := by
      simpa only [Y, ← pow_mul] using (hm i).2
    have hy : 0 ≤ ∫ w, Y i w ∂μ := integral_nonneg fun _ => sq_nonneg _
    refine hcs.trans ((mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hb)
      (Real.sqrt_nonneg _)).trans_eq ?_)
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 12), Real.sqrt_sq hy]
    unfold V
    ring
  have hsum : V ≤ (∫ w, S w ∂μ) * (Real.sqrt 12 * Real.sqrt V) := by
    have he : V = ∑ i, ∫ w, Y i w * S w ∂μ := by
      rw [← integral_finsetSum (f := fun i w => Y i w * S w) univ
        (fun i _ => (hp i).integrable_mul hs)]
      simp only [V, ← Finset.sum_mul, sq]
      rfl
    have hi : (∫ w, S w ∂μ) = ∑ i, ∫ w, Y i w ∂μ :=
      integral_finsetSum _ (fun i _ => (hp i).integrable (by norm_num))
    rw [hi, Finset.sum_mul]
    conv_lhs => rw [he]
    exact sum_le_sum fun i _ => hcross i
  change V ≤ 12 * (∫ w, S w ∂μ)^2
  rcases hv.eq_or_lt with hz | hz
  · rw [← hz]; positivity
  have hb : Real.sqrt V ≤ (∫ w, S w ∂μ) * Real.sqrt 12 := by
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos_of_pos hz)
    rw [Real.mul_self_sqrt hv, mul_assoc]
    exact hsum
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hb 2
  rwa [Real.sq_sqrt hv, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 12), mul_comm] at hsq

theorem gram_fourth (hm : Signed (gram A d a) K)
    (hK : 0 < K) (hn : 0 < (Fintype.card ι : ℝ)) (D : Operator ι) :
    Fourth (density (gram A d a) K) D (energy (gram A d a) K D) := by
  have law := density_law hm (gram_continuous A d a) hK hn D
  have := law.tilted_prob
  obtain ⟨hi, hb⟩ := vector_fourth (fun i w => D w i) (fun i =>
    ((continuous_apply i).comp D.continuous_of_finiteDimensional).measurable)
    (gram_projection hm hK hn D)
  refine ⟨(law.tilted_integrable _).mp hi, ?_⟩
  rw [law.expect, law.expect] at hb
  rw [← law.value]
  exact hb

theorem gram_symmetric_moment (hm : Signed (gram A d a) K)
    (hK : 0 < K) (hn : 0 < (Fintype.card ι : ℝ)) (D : Operator ι) (i : ι) :
    SymmetricMoment (density (gram A d a) K) (fun w => D w i) := by
  have law := density_law hm (gram_continuous A d a) hK hn D
  have := law.tilted_prob
  have h := diff_moment ((continuous_apply i).comp D.continuous_of_finiteDimensional).measurable
    (gram_projection hm hK hn D i)
  simp only [law.expect] at h
  exact h

/-- The three moment inputs to `strict_price_of_chamber`. The reference
law uses the same deformation observable, not the zero operator. -/
theorem chamber_moments {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {n : ℕ} {B : Basis (Fin n) ℝ V} {r : ℝ} {R : Band}
    (hr : R.Covers n K) (hs : SignedCondition B r) (hK : K = n * Real.cos r ^ 2) :
    let d := regularD n K
    let a := regularA n K
    let D := chamberDeformation B d a
    let ρ := density (gram D d a) K
    let τ := density (gram (0 : Operator (Fin n)) d a) K
    let q₂ := energy (gram D d a) K D
    (∀ i, SymmetricMoment ρ (fun w => D w i)) ∧ Fourth ρ D q₂ ∧
      Fourth τ D (energy (gram 0 d a) K D) := by
  intro d a D ρ τ q₂
  obtain ⟨hn, hk, _, hd, _, _, he⟩ := hr.bounds
  have hpos : 0 < K := by linarith only [hk]
  have hcard : 0 < (Fintype.card (Fin n) : ℝ) := by rw [Fintype.card_fin]; linarith only [hn]
  have hm := chamber_signed hs hK d a
  have hm₀ : Signed (gram (0 : Operator (Fin n)) d a) K :=
    regular_signed (by unfold d; linarith only [hd]) (by rwa [Fintype.card_fin])
  exact ⟨gram_symmetric_moment hm hpos hcard D, gram_fourth hm hpos hcard D,
    gram_fourth hm₀ hpos hcard D⟩

end
end SphericalCovering.AngularLoss
