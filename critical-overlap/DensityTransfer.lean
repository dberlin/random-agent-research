module
public import CriticalRates
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

@[expose] public section
namespace CriticalOverlap
noncomputable section
open Real Filter MeasureTheory
open scoped Topology

private lemma tangent {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    x*log x-y*log y ≤ (x-y)*(1+log x) := by
  rcases hy.eq_or_lt with h|h
  · rw [← h]; linarith
  have he := log_le_sub_one_of_pos (div_pos hx h)
  rw [log_div hx.ne' h.ne'] at he
  have hf := mul_le_mul_of_nonneg_left he h.le
  rw [mul_sub y (x/y),mul_div_cancel₀ _ h.ne'] at hf
  linarith

private lemma trunc_log {x y T : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 1 ≤ T) :
    x*log x-y*log y ≤ 1 + (1+log T)*|x-y| + (x^2+y^2)/T := by
  have hT : 0 < T := zero_lt_one.trans_le ht
  have hl := log_nonneg ht
  have hb : 0 ≤ (1+log T)*|x-y| := by positivity
  have hc : 0 ≤ (x^2+y^2)/T := by positivity
  rcases le_total x 1 with h|h
  · have hy1 := tangent zero_lt_one hy
    rw [log_one] at hy1
    linarith [mul_nonpos_of_nonneg_of_nonpos hx (log_nonpos hx h)]
  have hx' := zero_lt_one.trans_le h
  rcases le_total x y with he|he
  · exact le_trans ((tangent hx' hy).trans (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr he) (add_nonneg zero_le_one (log_nonneg h)))) (by positivity)
  rw [abs_of_nonneg (sub_nonneg.mpr he)]
  have hi := log_le_sub_one_of_pos (div_pos hx' hT)
  rw [log_div hx'.ne' hT.ne'] at hi
  have hj := mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr he)
  have hk : (x-y)*(x/T) ≤ (x^2+y^2)/T := by
    rw [← mul_div_assoc]; apply div_le_div_of_nonneg_right _ hT.le; nlinarith
  linarith [tangent hx' hy]

private lemma abs_trunc_log {x y T : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 1 ≤ T) :
    |x*log x-y*log y| ≤ 1 + (1+log T)*|x-y| + (x^2+y^2)/T := by
  refine abs_sub_le_iff.mpr ⟨trunc_log hx hy ht,?_⟩
  simpa only [abs_sub_comm y x,add_comm (y^2)] using trunc_log hy hx ht

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- No uniform bound away from zero, nor an essential supremum bound, is required. -/
structure DensityControl (μ : Measure Ω) (f : Ω → ℝ) : Prop where
  nonneg : ∀ᵐ x ∂μ, 0 ≤ f x
  first : Integrable f μ
  second : Integrable (fun x => f x ^ 2) μ

def densityEntropy (μ : Measure Ω) (f : Ω → ℝ) := ∫ x, f x * log (f x) ∂μ

private lemma ent_integrable {f : Ω → ℝ} (hf : DensityControl μ f) :
    Integrable (fun x => f x * log (f x)) μ := by
  have hm : AEStronglyMeasurable (fun x => f x * log (f x)) μ :=
    hf.first.aestronglyMeasurable.mul (Real.measurable_log.comp_aemeasurable
      hf.first.aemeasurable).aestronglyMeasurable
  apply ((integrable_const (1:ℝ) |>.add hf.first).add hf.second).mono' hm
  filter_upwards [hf.nonneg] with x hx
  simpa [Real.norm_eq_abs,abs_of_nonneg hx] using abs_trunc_log hx (le_refl 0) (le_refl 1)

theorem density_comparison {f g : Ω → ℝ} (hf : DensityControl μ f) (hg : DensityControl μ g)
    {T : ℝ} (ht : 1 ≤ T) :
    |densityEntropy μ f - densityEntropy μ g| ≤
      1 + (1+log T)*(∫ x, |f x-g x| ∂μ) + ((∫ x, f x^2 ∂μ)+(∫ x, g x^2 ∂μ))/T := by
  have h1 := ent_integrable hf
  have h2 := ent_integrable hg
  have h3 : Integrable (fun x => (1+log T)*|f x-g x|) μ :=
    (hf.first.sub hg.first).abs.const_mul (1+log T)
  have h4 : Integrable (fun x => (f x^2 + g x^2)/T) μ := (hf.second.add hg.second).div_const T
  have h5 : Integrable (fun x => 1+(1+log T)*|f x-g x|) μ := (integrable_const _).add h3
  rw [densityEntropy,densityEntropy,← integral_sub h1 h2]
  apply le_trans (abs_integral_le_integral_abs)
  have he := integral_mono_ae (h1.sub h2).abs (((integrable_const (1:ℝ)).add h3).add h4)
    (show ∀ᵐ x ∂μ, |f x*log (f x)-g x*log (g x)| ≤
        1 + (1+log T)*|f x-g x| + (f x^2+g x^2)/T by
      filter_upwards [hf.nonneg,hg.nonneg] with x hx hy using abs_trunc_log hx hy ht)
  apply he.trans_eq
  simp only [Pi.add_apply]
  rw [integral_add h5 h4,integral_add (integrable_const _) h3,
    integral_const,probReal_univ,one_smul,integral_const_mul,integral_div,integral_add hf.second hg.second]

/-- Entropy change is little-oh of log length, even on varying probability spaces. -/
theorem density_stability {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (ν : ∀ n, Measure (X n)) [∀ n, IsProbabilityMeasure (ν n)] (f g : ∀ n, X n → ℝ)
    (hf : ∀ n, DensityControl (ν n) (f n)) (hg : ∀ n, DensityControl (ν n) (g n))
    (hclose : Tendsto (fun n => ∫ x, |f n x-g n x| ∂ν n) atTop (𝓝 0))
    (k : ℕ) (hpow : ∀ᶠ n in atTop, (∫ x, (f n x)^2 ∂ν n)+(∫ x, (g n x)^2 ∂ν n) ≤
      ((n:ℝ)+1)^k) :
    Tendsto (fun n => (densityEntropy (ν n) (f n)-densityEntropy (ν n) (g n))/logLength n)
      atTop (𝓝 0) := by
  have hl := logLength_tendsto
  have hz := (hl.const_div_atTop 2).add (((hl.const_div_atTop 1).add_const (k:ℝ)).mul hclose)
  simp only [zero_add,mul_zero] at hz
  refine squeeze_zero_norm' ?_ hz
  filter_upwards [hpow,hl.eventually (eventually_gt_atTop 0)] with n hn hn0
  have ht : 1 ≤ ((n:ℝ)+1)^k := one_le_pow₀ (by simp)
  have he := density_comparison (hf n) (hg n) ht
  rw [log_pow] at he
  have hu := (div_le_one (zero_lt_one.trans_le ht)).mpr hn
  rw [Real.norm_eq_abs,abs_div,abs_of_pos hn0]
  let d := ∫ x, |f n x-g n x| ∂ν n
  change _ ≤ 2/logLength n+(1/logLength n+k)*d
  rw [show 2/logLength n+(1/logLength n+k)*d =
      (2 + (1 + (k:ℝ)*logLength n)*d)/logLength n by field_simp]
  apply div_le_div_of_nonneg_right _ hn0.le
  unfold d logLength; linarith only [he,hu]

/-- Real-time version of the block argument for the entropy of increments.
The linear bounds are inherited without enlarging either coefficient. -/
theorem window_rate (D : ℝ → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hlo : ∀ t : ℝ, 0 < t → a*t ≤ D t) (hhi : ∀ t : ℝ, 0 < t → D t ≤ b*t)
    (hadd : ∀ x y : ℝ, 0 < x → 0 < y → D x + D y ≤ D (x+y)) :
    ∃ r : ℝ, a ≤ r ∧ r ≤ b ∧ Tendsto (fun t => D t / t) atTop (𝓝 r) := by
  let S := (fun t => D t/t) '' Set.Ioi (0:ℝ)
  have hone : D 1 / 1 ∈ S := ⟨1,zero_lt_one,rfl⟩
  have hb : b ∈ upperBounds S := by
    rintro _ ⟨t,ht,rfl⟩; exact (div_le_iff₀ ht).mpr (hhi _ ht)
  have hs : BddAbove S := ⟨b,hb⟩
  refine ⟨sSup S,le_trans ((le_div_iff₀ zero_lt_one).mpr (hlo 1 zero_lt_one))
    (le_csSup hs hone),csSup_le ⟨_,hone⟩ hb,?_⟩
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro y hy
    obtain ⟨_,⟨t,ht,rfl⟩,hyt⟩ := exists_lt_of_lt_csSup (show S.Nonempty from ⟨_,hone⟩) hy
    change 0 < t at ht
    have hpos := (mul_nonneg ha ht.le).trans (hlo _ ht)
    have blocks (m : ℕ) (hm : 1 ≤ m) : (m:ℝ)*D t ≤ D (m*t) := by
      induction m,hm using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        have hm' : (0:ℝ) < m := by exact_mod_cast hm
        rw [Nat.cast_succ,add_mul,add_mul,one_mul,one_mul]
        exact (add_le_add ih le_rfl).trans (hadd _ _ (by positivity) ht)
    have hl : Tendsto (fun x : ℝ => D t / t - D t / x) atTop (𝓝 (D t / t)) := by
      have h0 : Tendsto (fun x : ℝ => D t / x) atTop (𝓝 0) := tendsto_id.const_div_atTop _
      simpa using h0.const_sub (D t/t)
    filter_upwards [hl.eventually (lt_mem_nhds hyt),eventually_gt_atTop t] with x hx htx
    have hx0 := ht.trans htx
    let m := ⌊x/t⌋₊
    have hm : 1 ≤ m := Nat.le_floor (by simp [(one_le_div ht).mpr htx.le])
    have hm0 : (0:ℝ) < m := by exact_mod_cast hm
    have hx1 : (m:ℝ)*t ≤ x := (le_div_iff₀ ht).mp (Nat.floor_le (by positivity))
    have hx2 : D (m*t) ≤ D x := by
      rcases hx1.eq_or_lt with he|he
      · rw [he]
      have hj := hadd (m*t) (x-m*t) (by positivity) (by linarith)
      rw [add_sub_cancel] at hj
      linarith [hlo (x-m*t) (by linarith),mul_nonneg ha (sub_nonneg.mpr hx1)]
    have hf : x/t < (m:ℝ)+1 := Nat.lt_floor_add_one _
    apply lt_of_lt_of_le hx
    change D t / t - D t / x ≤ D x / x
    rw [sub_le_iff_le_add,← add_div,div_le_div_iff₀ ht hx0]
    have he := (div_lt_iff₀ ht).mp hf
    linarith only [mul_le_mul_of_nonneg_left he.le hpos,
      mul_le_mul_of_nonneg_right ((blocks m hm).trans hx2) ht.le]
  · intro y hy; filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact lt_of_le_of_lt (le_csSup hs (show D t/t ∈ S from ⟨t,ht,rfl⟩)) hy

namespace CriticalSource

variable (s : CriticalSource)

def zeroProb (n : ℕ) (m : Mask n) := prob (s.law n) (fun x => peak (s.law n) m x ≤ 0)

def maskCost (n : ℕ) :=
  finiteKL (tiltedMask (s.mask n) (s.zeroProb n)) (s.mask n)

def inputCost (n : ℕ) :=
  (∑ m, s.mask n m * s.zeroProb n m * (-log (s.zeroProb n m))) / s.walk.survive n 0

lemma costs_add (n : ℕ) (hn : 0 < n) :
    s.inputCost n + s.maskCost n = -log (s.walk.survive n 0) := by
  obtain ⟨c,_,hc,_,h⟩ := s.walk.survival_order
  have hs : s.walk.survive n 0 ≠ 0 := by
    intro he; have hh := (h n hn).1; rw [he,zero_mul] at hh; linarith
  have hp (m : Mask n) : 0 ≤ s.zeroProb n m := by
    unfold zeroProb prob; apply Finset.sum_nonneg; intro x _; split
    · exact (mass_pos _ _).le
    · exact le_rfl
  have hsum : survivalMass (s.mask n) (s.zeroProb n) = s.walk.survive n 0 := s.peak_survival n 0
  have he := survival_kl_identity (fun _ : Unit => 1) (fun _ => 1) (s.mask n)
    (s.zeroProb n) (s.mask_nonneg n) hp
  simp only [Finset.univ_unique,Finset.sum_singleton,one_mul,hsum] at he
  unfold inputCost maskCost; rw [he,mul_div_cancel_left₀ _ hs,sub_add_cancel]

/-- The two costs of surviving at the zero barrier have a fixed total
logarithmic coefficient, without assuming that either cost has a limit. -/
theorem combined_cost :
    Tendsto (fun n => (s.inputCost n + s.maskCost n)/logLength n) atTop (𝓝 (1/2)) := by
  obtain ⟨c,C,hc,hC,h⟩ := s.walk.survival_order
  have lim (k : ℝ) : Tendsto (fun n => 1/2 - k/logLength n) atTop (𝓝 (1/2)) := by
    simpa only [sub_zero] using (logLength_tendsto.const_div_atTop k).const_sub ((1:ℝ)/2)
  have bounds (n : ℕ) (hn : 0 < n) :
      1/2 - log (2*C) / logLength n ≤ (s.inputCost n + s.maskCost n)/logLength n ∧
      (s.inputCost n + s.maskCost n)/logLength n ≤ 1/2 - log c/logLength n := by
    obtain ⟨hl,hu⟩ := h n hn
    have hp : 0 < s.walk.survive n 0 := pos_of_mul_pos_left (hc.trans_le hl) (sqrt_nonneg _)
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have ha : √((n:ℝ)+1) ≤ 2*√(n:ℝ) := by
      nlinarith [sq_sqrt (show 0 ≤ (n:ℝ)+1 by positivity),sq_sqrt (Nat.cast_nonneg n),sqrt_nonneg (n:ℝ)]
    have hlo : c ≤ s.walk.survive n 0 * √((n:ℝ)+1) :=
      hl.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by linarith)) hp.le)
    have hhi : s.walk.survive n 0 * √((n:ℝ)+1) ≤ 2*C := by
      linarith [mul_le_mul_of_nonneg_left ha hp.le]
    have lo := log_le_log hc hlo
    have hi := log_le_log (show 0 < s.walk.survive n 0 * √((n:ℝ)+1) by positivity) hhi
    rw [log_mul hp.ne' (by positivity),log_sqrt (by positivity)] at lo hi
    have hl0 : 0 < logLength n := log_pos (by linarith)
    rw [costs_add s n hn]
    constructor <;> field_simp <;> unfold logLength <;> linarith
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (lim (log (2*C))) (lim (log c))
  · filter_upwards [eventually_gt_atTop 0] with n hn using (bounds n hn).1
  · filter_upwards [eventually_gt_atTop 0] with n hn using (bounds n hn).2

/-- Only one entropy rate has to be identified; the other is then forced. -/
theorem input_rate_iff {r : ℝ} :
    Tendsto (fun n => s.inputCost n / logLength n) atTop (𝓝 (1/2-r)) ↔
      Tendsto (fun n => s.maskCost n / logLength n) atTop (𝓝 r) := by
  constructor
  · intro h
    simpa only [add_div, add_sub_cancel_left, sub_sub_cancel] using s.combined_cost.sub h
  · intro h
    simpa only [add_div, add_sub_cancel_right] using s.combined_cost.sub h

end CriticalSource

end
end CriticalOverlap
