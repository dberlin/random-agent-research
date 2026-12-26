module
public import ProductLawForward
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace PartialComposition.ProductLaw
open Finset MeasureTheory Filter Topology
open scoped Classical Real FourierTransform SchwartzMap

/-! ### Translation and finite frequency expansion for the bounded dual test -/

namespace Tail

variable {I : Type} [Fintype I]

def cis (v : ℝ) : ℂ := Complex.exp (Complex.I * v)

lemma norm_cis (v : ℝ) : ‖cis v‖ = 1 := by
  rw [cis, mul_comm, Complex.norm_exp_ofReal_mul_I]

@[fun_prop] lemma continuous_cis : Continuous cis := by unfold cis; fun_prop

lemma cis_add (x y : ℝ) : cis (x + y) = cis x * cis y := by
  simp [cis, mul_add, Complex.exp_add]

lemma cis_sum (f : I → ℝ) : cis (∑ i, f i) = ∏ i, cis (f i) := by
  rw [cis, Complex.ofReal_sum, mul_sum, Complex.exp_sum]
  rfl

lemma cis_nat (k : ℕ) (u : ℝ) : cis u ^ k = cis (k * u) := by
  induction k with
  | zero => simp [cis]
  | succ k ih => rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, cis_add]

/-- A nonnegative-frequency parameter vector after centering by `s` and
scaling by the original normalized cost vector `h`. -/
def frequency (h s : I → ℝ) (k : I → ℕ) : ℝ := ∑ i, (k i - s i) * h i

/-- Local phases have modulus one, including after any translation. -/
def packet (h s a u : I → ℝ) (x : Cube I) (t : ℝ) : ℂ :=
  ∏ i, (bit i x : ℂ) * cis (-s i * (h i*t + u i)) *
    blaschke (a i) (x i) (cis (h i*t + u i))

def coeff (s a u : I → ℝ) (k : I → ℕ) : ℂ :=
  ∏ i, blaschkeCoeff (a i) (k i) * cis ((k i - s i) * u i)

def modes (I : Type) [Fintype I] (m : ℕ) := Fintype.piFinset (fun _ : I => range (m+1))

def partialPacket (h s a u : I → ℝ) (x : Cube I) (m : ℕ) (t : ℝ) : ℂ :=
  ∏ i, (bit i x : ℂ) * cis (-s i * (h i*t + u i)) *
    ∑ k ∈ range (m+1), blaschkeCoeff (a i) k * ((bit i x : ℂ) * cis (h i*t + u i)) ^ k

def character (k : I → ℕ) (x : Cube I) : ℝ := ∏ i, bit i x ^ (k i+1)

lemma partialPacket_sum (h s a u : I → ℝ) (x : Cube I) (m : ℕ) (t : ℝ) :
    partialPacket h s a u x m t = ∑ k ∈ modes I m,
      coeff s a u k * (character k x : ℂ) * cis (frequency h s k * t) := by
  unfold partialPacket modes
  simp_rw [mul_sum]
  rw [prod_univ_sum]
  refine sum_congr rfl fun k _ => ?_
  unfold coeff character frequency
  rw [sum_mul, cis_sum, Complex.ofReal_prod, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [mul_pow, cis_nat, Complex.ofReal_pow, pow_succ]
  have he : cis (-s i * (h i*t + u i)) * cis (k i * (h i*t + u i)) =
      cis ((k i - s i) * u i) * cis ((k i - s i) * h i * t) := by
    rw [← cis_add, ← cis_add]; congr 1; ring
  linear_combination blaschkeCoeff (a i) (k i) * (bit i x : ℂ) ^ k i * bit i x * he

lemma norm_packet (h s a u : I → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i < 1) (x : Cube I) (t : ℝ) :
    ‖packet h s a u x t‖ = 1 := by
  unfold packet
  rw [norm_prod]
  refine prod_eq_one fun i _ => ?_
  rw [norm_mul, norm_mul, norm_cis, blaschke_norm_eq_one (ha i).1 (ha i).2 _ (norm_cis _),
    Complex.norm_real, Real.norm_eq_abs, bit, abs_sgn, one_mul, one_mul]

lemma norm_partialPacket (h s a u : I → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i < 1)
    (x : Cube I) (m : ℕ) (t : ℝ) :
    ‖partialPacket h s a u x m t‖ ≤ ∏ i, 2 / (1-a i) := by
  unfold partialPacket
  rw [norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
  intro i _
  rw [norm_mul, norm_mul, norm_cis, Complex.norm_real, Real.norm_eq_abs, bit, abs_sgn, one_mul, one_mul]
  exact norm_blaschke_partial_sum_le (ha i).1 (ha i).2 (x i) (norm_cis _).le _

private lemma partial_local {a : ℝ} (ha : 0 ≤ a ∧ a < 1) (σ : Bool) (v : ℝ) :
    Tendsto (fun m : ℕ => ∑ k ∈ range (m+1), blaschkeCoeff a k * ((sgn σ : ℂ) * cis v)^k)
      atTop (𝓝 (blaschke a σ (cis v))) := by
  have hn : ‖-(a : ℂ) * ((sgn σ : ℂ) * cis v)‖ < 1 := by
    rw [norm_mul, norm_neg, norm_mul, norm_cis, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_sgn, abs_of_nonneg ha.1, mul_one, mul_one]
    exact ha.2
  have ht := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hn).const_mul
    (((1-a^2 : ℝ) : ℂ) * ((sgn σ : ℂ)*cis v))).div_const (1 + (a : ℂ) * sgn σ * cis v)
  rw [mul_zero, zero_div] at ht
  have he := ht.const_sub (blaschke a σ (cis v))
  rw [sub_zero] at he
  refine he.congr fun m => ?_
  have h := blaschke_partial_sum_diff ha.1 ha.2 σ (norm_cis v).le (m+1) (by omega)
  rw [Nat.add_sub_cancel] at h
  rw [← h, sub_sub_cancel]

lemma partialPacket_limit (h s a u : I → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i < 1)
    (x : Cube I) (t : ℝ) :
    Tendsto (fun m => partialPacket h s a u x m t) atTop (𝓝 (packet h s a u x t)) := by
  unfold partialPacket packet
  refine tendsto_finsetProd _ fun i _ => ?_
  exact (partial_local (ha i) (x i) _).const_mul _

/-- Angular-frequency inverse transform; the factor `1/(2π)` is in `g`. -/
def synthesis (g : ℝ → ℂ) (y : ℝ) := ∫ t, g t * cis (y*t)

lemma integrable_synthesis {g : ℝ → ℂ} (hg : Integrable g) (y : ℝ) :
    Integrable (fun t => g t * cis (y*t)) := by
  refine hg.norm.mono' (hg.aestronglyMeasurable.mul (by fun_prop)) (ae_of_all _ fun t => ?_)
  rw [norm_mul, norm_cis, mul_one]

lemma synthesis_bound (g : ℝ → ℂ) (y : ℝ) : ‖synthesis g y‖ ≤ ∫ t, ‖g t‖ := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [norm_mul, norm_cis, mul_one]

lemma partialPacket_integral (h s a u : I → ℝ) (x : Cube I) (m : ℕ)
    {g : ℝ → ℂ} (hg : Integrable g) :
    (∫ t, g t * partialPacket h s a u x m t) =
      ∑ k ∈ modes I m, (coeff s a u k * synthesis g (frequency h s k)) * character k x := by
  have he (t : ℝ) : g t * partialPacket h s a u x m t =
      ∑ k ∈ modes I m, (coeff s a u k * (character k x : ℂ)) * (g t * cis (frequency h s k * t)) := by
    rw [partialPacket_sum, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun k _ => (integrable_synthesis hg _).const_mul _)]
  refine sum_congr rfl fun k _ => ?_
  rw [integral_const_mul]
  unfold synthesis
  ring

lemma modes_mono {m n : ℕ} (hm : m ≤ n) : modes I m ⊆ modes I n := by
  intro k hk
  exact Fintype.mem_piFinset.mpr fun i => range_mono (Nat.succ_le_succ hm) (Fintype.mem_piFinset.mp hk i)

/-- A bounded frequency interval sees only finitely many modes. No lower
bound on a sequence of weights is necessary, only positivity in each row. -/
lemma modes_exhaust {h : I → ℝ} (hh : ∀ i, 0 < h i) (s : I → ℝ) (c : ℝ) :
    ∃ m : ℕ, ∀ k : I → ℕ, k ∉ modes I m → c ≤ frequency h s k := by
  choose N hN using fun i => exists_nat_gt ((c + ∑ j, s j * h j) / h i)
  refine ⟨univ.sup N, fun k hk => ?_⟩
  have he : ∃ i, univ.sup N < k i := by
    by_contra! hn
    exact hk (Fintype.mem_piFinset.mpr fun i => mem_range.mpr (Nat.lt_succ_of_le (hn i)))
  obtain ⟨i,hi⟩ := he
  have hi' : (N i : ℝ) < (k i : ℝ) := by exact_mod_cast (le_sup (mem_univ i)).trans_lt hi
  have h1 := (div_lt_iff₀ (hh i)).mp ((hN i).trans hi')
  have h2 := single_le_sum (f := fun j => (k j : ℝ) * h j)
    (fun j _ => mul_nonneg (by positivity) (hh j).le) (mem_univ i)
  simp only [frequency, sub_mul, sum_sub_distrib]
  linarith

lemma packet_integral_limit (h s a u : I → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i < 1)
    {g : ℝ → ℂ} (hg : Integrable g) (x : Cube I) :
    Tendsto (fun m => ∫ t, g t * partialPacket h s a u x m t) atTop
      (𝓝 (∫ t, g t * packet h s a u x t)) := by
  refine tendsto_integral_of_dominated_convergence (fun t => ‖g t‖ * ∏ i, 2/(1-a i))
    (fun m => ?_) (hg.norm.mul_const _) (fun m => ae_of_all _ fun t => ?_)
    (ae_of_all _ fun t => (partialPacket_limit h s a u ha x t).const_mul _)
  · exact hg.aestronglyMeasurable.mul (by unfold partialPacket; fun_prop)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_partialPacket h s a u ha x m t) (norm_nonneg _)

lemma packet_integral (h s a u : I → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i < 1)
    {g : ℝ → ℂ} (hg : Integrable g) {c : ℝ} (hc : ∀ y, c ≤ y → synthesis g y = 0)
    {m : ℕ} (hm : ∀ k : I → ℕ, k ∉ modes I m → c ≤ frequency h s k) (x : Cube I) :
    (∫ t, g t * packet h s a u x t) =
      ∑ k ∈ modes I m, (coeff s a u k * synthesis g (frequency h s k)) * character k x := by
  refine tendsto_nhds_unique (packet_integral_limit h s a u ha hg x) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop m] with n hn
  rw [partialPacket_integral _ _ _ _ _ _ hg]
  exact sum_subset (modes_mono hn) fun k _ hk => by rw [hc _ (hm k hk), mul_zero, zero_mul]

section Average
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Averaging over arbitrary translated coordinates. `U` specifies the
actual added angles, i.e. including the factor of `h`. -/
def test (μ : Measure Ω) (U : Ω → I → ℝ) (h s a : I → ℝ) (g : ℝ → ℂ) (x : Cube I) : ℝ :=
  (∫ ω, (∫ t, g t * packet h s a (U ω) x t) ∂μ).re

def meanCoeff (μ : Measure Ω) (U : Ω → I → ℝ) (s a : I → ℝ) (k : I → ℕ) : ℂ :=
  ∫ ω, coeff s a (U ω) k ∂μ

private lemma integrable_coeff (s a : I → ℝ) {U : Ω → I → ℝ}
    (hU : ∀ i, Measurable fun ω => U ω i) (k : I → ℕ) :
    Integrable (fun ω => coeff s a (U ω) k) μ := by
  have he (ω : Ω) : ‖coeff s a (U ω) k‖ = ∏ i, ‖blaschkeCoeff (a i) (k i)‖ := by
    simp only [coeff, norm_prod, norm_mul, norm_cis, mul_one]
  refine (integrable_const _).mono' ?_ (ae_of_all _ fun ω => (he ω).le)
  refine Measurable.aestronglyMeasurable ?_
  unfold coeff
  exact Finset.measurable_prod _ fun i _ =>
    measurable_const.mul (continuous_cis.measurable.comp (measurable_const.mul (hU i)))

lemma meanCoeff_bound (μ : Measure Ω) [IsProbabilityMeasure μ] (U : Ω → I → ℝ)
    (s a : I → ℝ) (k : I → ℕ) :
    ‖meanCoeff μ U s a k‖ ≤ ∏ i, ‖blaschkeCoeff (a i) (k i)‖ := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [coeff, norm_prod, norm_mul, norm_cis, mul_one, integral_const, probReal_univ, one_smul]

/-- The finite expansion is exact *after* Fourier inversion. The bound on
modes can be chosen independently of the translation distribution. -/
lemma test_expansion (h s a : I → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i < 1)
    {U : Ω → I → ℝ} (hU : ∀ i, Measurable fun ω => U ω i)
    {g : ℝ → ℂ} (hg : Integrable g) {c : ℝ} (hc : ∀ y, c ≤ y → synthesis g y = 0)
    {m : ℕ} (hm : ∀ k : I → ℕ, k ∉ modes I m → c ≤ frequency h s k) (x : Cube I) :
    test μ U h s a g x =
      ∑ k ∈ modes I m, (meanCoeff μ U s a k * synthesis g (frequency h s k)).re * character k x := by
  unfold test
  simp_rw [packet_integral h s a _ ha hg hc hm x]
  rw [integral_finsetSum _ (fun k _ =>
    ((integrable_coeff s a hU k).mul_const _).mul_const _), Complex.re_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [integral_mul_const, integral_mul_const, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  rfl

/-- Recenter the compactly supported filter when the signs have been regularized.
The budget stays at the *original* S+zT, not the regularized one. -/
lemma test_is_parityFilter {w b : I → ℝ} (hw : ∀ i, 0 < w i) (hT : 0 < totalT w b)
    (s a : I → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i < 1)
    {U : Ω → I → ℝ} (hU : ∀ i, Measurable fun ω => U ω i)
    {g : ℝ → ℂ} (hg : Integrable g) {z δ : ℝ} (hc : ∀ y, -z-δ ≤ y → synthesis g y = 0)
    (hs : ∑ i, (s i - coordS b i) * normWeight w b i ≤ δ) :
    ∃ (K : Finset (I → ℕ)) (c : (I → ℕ) → ℝ) (f : ℝ → ℝ),
      (∀ y, -z ≤ y → f y = 0) ∧
      parityFilter w b K c f = test μ U (normWeight w b) s a g := by
  let r := normWeight w b
  let D := ∑ i, (s i - coordS b i)*r i
  obtain ⟨m,hm⟩ := modes_exhaust (h := r) (fun i => div_pos (hw i) hT) s (-z-δ)
  refine ⟨modes I m, fun k => (meanCoeff μ U s a k * synthesis g (frequency r s k)).re,
    fun y => if -z ≤ y then 0 else 1, fun y hy => ite_eq_left hy, ?_⟩
  ext x
  rw [test_expansion _ _ _ ha hU hg hc hm, parityFilter]
  refine sum_congr rfl fun k _ => ?_
  have he : ((∑ i, (k i : ℝ) * w i) - totalR w b) / totalT w b =
      frequency r s k + D := by
    unfold frequency totalR D r normWeight
    rw [← sum_sub_distrib, sum_div, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [he]
  change _ * _ * character k x = _
  split
  · next h =>
    have hD : D ≤ δ := hs
    simp only [hc _ (by linarith : -z-δ ≤ frequency r s k), mul_zero, Complex.zero_re]
  · rw [mul_one]

/-- Uniform norm bound without any cutoff on the translations. -/
lemma test_bound (μ : Measure Ω) [IsProbabilityMeasure μ] (U : Ω → I → ℝ)
    (h s a : I → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i < 1) (g : ℝ → ℂ) (x : Cube I) :
    |test μ U h s a g x| ≤ ∫ t, ‖g t‖ := by
  have he (ω : Ω) : ‖∫ t, g t * packet h s a (U ω) x t‖ ≤ ∫ t, ‖g t‖ := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp only [norm_mul, norm_packet _ _ _ _ ha, mul_one]
  exact (Complex.abs_re_le_norm _).trans (norm_integral_le_of_norm_le_const (ae_of_all _ he)
    |>.trans_eq (by rw [probReal_univ, mul_one]))

end Average

/-! ### Compact Fourier cutoffs and uniform inversion bounds -/

lemma exists_cutoff (z : ℝ) {δ M : ℝ} (hδ : 0 < δ) (hM : z + 2*δ < M) :
    ∃ g : ℝ → ℂ, Integrable g ∧
      (∀ y, -z-δ ≤ y → synthesis g y = 0) ∧
      (∀ y, 0 ≤ (synthesis g y).re ∧ (synthesis g y).re ≤ 1) ∧
      (∀ y, z+2*δ ≤ y → y ≤ M → synthesis g (-y) = 1) := by
  let d := 2 * π
  have hd : 0 < d := by unfold d; positivity
  let C := (-(M+z+2*δ)/2) / d
  let r := ((M-z-2*δ)/2) / d
  let R := ((M-z)/2) / d
  let F : ContDiffBump C := ⟨r,R,div_pos (by linarith) hd,
    (div_lt_div_iff_of_pos_right hd).mpr (by linarith)⟩
  let f : 𝓢(ℝ, ℂ) := (F.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp F.contDiff)
  let g : ℝ → ℂ := (𝓕 f : 𝓢(ℝ, ℂ))
  have he (y : ℝ) : synthesis g y = F (y/d) := by
    have h1 : (𝓕⁻ g) (y/d) = (F (y/d) : ℂ) := by
      unfold g
      rw [← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq]
      rfl
    rw [← h1, Real.fourierInv_eq']
    unfold synthesis
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    have h2 : 2 * π * inner ℝ t (y / d) = y * t := by
      rw [RCLike.inner_apply, conj_trivial]
      change d * ((y/d)*t) = _
      field_simp
    dsimp only
    rw [h2, smul_eq_mul, cis, mul_comm Complex.I, mul_comm (g t)]
  refine ⟨g, (𝓕 f).integrable, ?_, ?_, ?_⟩
  · intro y hy
    rw [he, F.zero_of_le_dist, Complex.ofReal_zero]
    rw [Real.dist_eq]
    refine le_trans ?_ (le_abs_self _)
    change R ≤ y/d - C
    unfold R C
    rw [← sub_div, div_le_div_iff_of_pos_right hd]
    linarith
  · intro y
    rw [he, Complex.ofReal_re]
    exact ⟨F.nonneg, F.le_one⟩
  · intro y hy hy'
    rw [he, F.one_of_mem_closedBall, Complex.ofReal_one]
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    change -r ≤ -y/d - C ∧ -y/d - C ≤ r
    unfold r C
    rw [← sub_div, ← neg_div, div_le_div_iff_of_pos_right hd, div_le_div_iff_of_pos_right hd]
    constructor <;> linarith

section Inversion
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def meanPacket (μ : Measure Ω) (U : Ω → I → ℝ) (h s a : I → ℝ) (x : Cube I) (t : ℝ) : ℂ :=
  ∫ ω, packet h s a (U ω) x t ∂μ

lemma meanPacket_bound (μ : Measure Ω) [IsProbabilityMeasure μ] (U : Ω → I → ℝ)
    (h s a : I → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i < 1) (x : Cube I) (t : ℝ) :
    ‖meanPacket μ U h s a x t‖ ≤ 1 := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [norm_packet _ _ _ _ ha, integral_const, probReal_univ, one_smul]

lemma test_swap (μ : Measure Ω) [IsProbabilityMeasure μ] {U : Ω → I → ℝ}
    (hU : ∀ i, Measurable fun ω => U ω i)
    (h s a : I → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i < 1) {g : ℝ → ℂ} (hg : Integrable g)
    (x : Cube I) :
    Integrable (fun t => g t * meanPacket μ U h s a x t) ∧
      test μ U h s a g x = (∫ t, g t * meanPacket μ U h s a x t).re := by
  have hp : Measurable fun p : Ω × ℝ => packet h s a (U p.1) x p.2 := by
    have hu (i : I) : Measurable (fun p : Ω × ℝ => U p.1 i) := (hU i).comp measurable_fst
    unfold packet blaschke
    fun_prop
  have hprod : Integrable (Function.uncurry (fun ω t => g t * packet h s a (U ω) x t))
      (μ.prod volume) := by
    refine (hg.norm.comp_snd μ).mono' ((hg.comp_snd μ).aestronglyMeasurable.mul
      hp.aestronglyMeasurable) (ae_of_all _ fun p => ?_)
    simp only [Function.uncurry, norm_mul, norm_packet _ _ _ _ ha, mul_one, le_refl]
  have h1 := hprod.integral_prod_right
  have h2 := integral_integral_swap hprod
  simp only [Function.uncurry, integral_const_mul] at h1 h2
  exact ⟨h1, congrArg Complex.re h2⟩

/-- The phase comparison only has to hold on a bounded interval. Outside it
unit modulus gives an explicit integrable majorant, uniformly over the cube. -/
lemma test_compare (μ : Measure Ω) [IsProbabilityMeasure μ] {U : Ω → I → ℝ}
    (hU : ∀ i, Measurable fun ω => U ω i) (h s a : I → ℝ)
    (ha : ∀ i, 0 ≤ a i ∧ a i < 1) {g : ℝ → ℂ} (hg : Integrable g)
    (x : Cube I) {D Y ε R : ℝ} (hD : |D| ≤ 1) (hε : 0 ≤ ε)
    (herr : ∀ t : ℝ, |t| ≤ R → ‖meanPacket μ U h s a x t - D * cis (-Y*t)‖ ≤ ε) :
    |test μ U h s a g x - D * (synthesis g (-Y)).re| ≤
      ε * (∫ t, ‖g t‖) + 2 * (∫ t, if R < |t| then ‖g t‖ else 0) := by
  obtain ⟨hi,he⟩ := test_swap μ hU h s a ha hg x
  have ht : Integrable (fun t => if R < |t| then ‖g t‖ else 0) :=
    hg.norm.indicator (measurableSet_lt measurable_const continuous_abs.measurable)
  rw [he, ← Complex.re_ofReal_mul, ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  unfold synthesis
  rw [← integral_const_mul, ← integral_sub hi ((integrable_synthesis hg _).const_mul _),
    ← integral_const_mul, ← integral_const_mul, ← integral_add (hg.norm.const_mul _) (ht.const_mul _)]
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    (hi.sub ((integrable_synthesis hg _).const_mul _)).norm
    ((hg.norm.const_mul _).add (ht.const_mul _)) fun t => ?_)
  dsimp only
  rw [show g t * meanPacket μ U h s a x t - (D : ℂ) * (g t * cis (-Y*t)) =
      g t * (meanPacket μ U h s a x t - D * cis (-Y*t)) by ring, norm_mul]
  split
  · have hh : ‖meanPacket μ U h s a x t - D * cis (-Y*t)‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_cis, mul_one, Complex.norm_real, Real.norm_eq_abs]
      linarith [meanPacket_bound μ U h s a ha x t]
    rw [mul_comm 2]
    exact (mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans (le_add_of_nonneg_left (by positivity))
  · next hx =>
    rw [mul_zero, add_zero, mul_comm ε]
    exact mul_le_mul_of_nonneg_left (herr t (not_lt.mp hx)) (norm_nonneg _)

end Inversion

private lemma cutoff_tail {g : ℝ → ℂ} (hg : Integrable g) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ (∫ t, if R < |t| then ‖g t‖ else 0) < ε := by
  let f := fun n : ℕ => fun t : ℝ => if (n:ℝ) < |t| then ‖g t‖ else 0
  have hl : Tendsto (fun n => ∫ t, f n t) atTop (𝓝 (∫ _ : ℝ, (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun t => ‖g t‖) ?_ hg.norm
      (fun n => ae_of_all _ fun t => ?_) (ae_of_all _ fun t => ?_)
    · exact fun n => (hg.norm.indicator
        (measurableSet_lt (measurable_const (a := (n:ℝ))) continuous_abs.measurable)).aestronglyMeasurable
    · unfold f
      split <;> simp
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |t|)] with n hn
      exact (ite_eq_right (not_lt.mpr hn)).symm
  rw [integral_zero] at hl
  obtain ⟨n,hn,hn'⟩ := ((hl.eventually (gt_mem_nhds hε)).and (eventually_gt_atTop 0)).exists
  exact ⟨n, by exact_mod_cast hn', hn⟩

def above (z x : ℝ) : ℝ := if z < x then 1 else 0

def weighted (b : I → ℝ) (f : Cube I → ℝ) := unifAvg (fun x => prodDensity b x * f x)

lemma weighted_const (b : I → ℝ) (c : ℝ) : weighted b (fun _ => c) = c := by
  simp only [weighted, mul_comm _ c, unifAvg_mul_left, unifAvg_prodDensity, mul_one]

lemma weighted_mono {b : I → ℝ} (hb : ∀ i, |b i| ≤ 1) {f g : Cube I → ℝ}
    (hf : ∀ x, f x ≤ g x) : weighted b f ≤ weighted b g :=
  unifAvg_mono fun x => mul_le_mul_of_nonneg_left (hf x) (prodDensity_nonneg hb x)

lemma weighted_add (b : I → ℝ) (f g : Cube I → ℝ) :
    weighted b (fun x => f x + g x) = weighted b f + weighted b g := by
  simp only [weighted, mul_add, unifAvg_add]

lemma weighted_sub (b : I → ℝ) (f g : Cube I → ℝ) :
    weighted b (fun x => f x - g x) = weighted b f - weighted b g := by
  simp only [weighted, mul_sub, unifAvg_sub]

lemma weighted_scale (b : I → ℝ) (f : Cube I → ℝ) (c : ℝ) :
    weighted b (fun x => c * f x) = c * weighted b f := by
  unfold weighted
  simp only [mul_left_comm _ c, unifAvg_mul_left]

private lemma tail_window (z : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ M : ℝ, 0 < δ ∧ z + 3*δ < M ∧
      stdGaussianCDF (-z) - stdGaussianCDF (-(z+3*δ)) + stdGaussianCDF (-M) < ε := by
  let f := fun t : ℝ => Real.exp (-t^2/2)
  let s := fun n : ℕ => Set.Ioi (z + 3*((n:ℝ)+1)⁻¹)
  have hu : ⋃ n, s n = Set.Ioi z := by
    ext t
    simp only [Set.mem_iUnion, s, Set.mem_Ioi]
    constructor
    · rintro ⟨n,hn⟩
      exact lt_trans (lt_add_of_pos_right _ (by positivity)) hn
    intro ht
    obtain ⟨n,hn⟩ := exists_nat_gt (3 / (t - z))
    refine ⟨n, ?_⟩
    have hh : 3 < (t-z)*((n:ℝ)+1) := by
      have h1 := (div_lt_iff₀ (sub_pos.mpr ht)).mp hn
      nlinarith
    rw [← div_eq_mul_inv, ← lt_sub_iff_add_lt', div_lt_iff₀ (by positivity)]
    exact hh
  have hm : Monotone s := by
    intro m n hmn
    exact Set.Ioi_subset_Ioi (by gcongr)
  have ht := tendsto_setIntegral_of_monotone (f := f)
    (μ := volume) (fun _ => measurableSet_Ioi (a := _)) hm
    (by rw [hu]; exact (integrableOn_exp_neg_sq_div_two z).mono_set Set.Ioi_subset_Ici_self)
  rw [hu] at ht
  have hp (x : ℝ) : stdGaussianCDF (-x) =
      (Real.sqrt (2*π))⁻¹ * ∫ t in Set.Ioi x, f t := by
    rw [stdGaussianCDF_neg_eq, integral_Ici_eq_integral_Ioi]
  have h1 : Tendsto (fun n : ℕ => stdGaussianCDF (-z) -
      stdGaussianCDF (-(z+3*((n:ℝ)+1)⁻¹))) atTop (𝓝 0) := by
    simp_rw [hp]
    simpa [s] using (ht.const_mul (Real.sqrt (2*π))⁻¹).const_sub
      ((Real.sqrt (2*π))⁻¹ * ∫ t in Set.Ioi z, f t)
  have h2 : Tendsto (fun M : ℝ => stdGaussianCDF (-M)) atTop (𝓝 0) := by
    simp_rw [hp]
    simpa using (tendsto_integral_Ioi_zero (μ := volume) (f := f) tendsto_id).const_mul
      (Real.sqrt (2*π))⁻¹
  have he : 0 < ε/2 := by positivity
  obtain ⟨n,hn⟩ := (h1.eventually (gt_mem_nhds he)).exists
  obtain ⟨M,hM,hM'⟩ := ((h2.eventually (gt_mem_nhds he)).and
    (eventually_gt_atTop (z + 3*((n:ℝ)+1)⁻¹))).exists
  exact ⟨_,M,by positivity,hM',by linarith⟩

private lemma cut_error {z δ M : ℝ} (hd : 0 < δ) (hm : z+3*δ < M)
    {g : ℝ → ℂ} (hz : ∀ y, -z-δ ≤ y → synthesis g y = 0)
    (hg : ∀ y, 0 ≤ (synthesis g y).re ∧ (synthesis g y).re ≤ 1)
    (hone : ∀ y, z+2*δ ≤ y → y ≤ M+δ → synthesis g (-y) = 1) (X Y : ℝ) :
    |(synthesis g (-Y)).re - above z X| ≤
      above z X - above (z+3*δ) X + above M X + δ⁻¹ * |Y-X| := by
  obtain ⟨hl,hu⟩ := hg (-Y)
  have hh : 0 ≤ δ⁻¹ * |Y-X| := by positivity
  have hsmall : δ⁻¹ * |Y-X| < 1 → -δ < Y-X ∧ Y-X < δ := by
    intro h
    rw [← div_eq_inv_mul, div_lt_one hd] at h
    exact abs_lt.mp h
  unfold above
  by_cases hx : z < X
  · rw [ite_eq_left hx, abs_of_nonpos (by linarith)]
    by_cases h1 : z+3*δ < X
    · rw [ite_eq_left h1]
      by_cases h2 : M < X
      · rw [ite_eq_left h2]; linarith
      rw [ite_eq_right h2]
      by_cases he : δ⁻¹ * |Y-X| < 1
      · obtain ⟨h3,h4⟩ := hsmall he
        rw [hone Y (by linarith) (by linarith), Complex.one_re]
        linarith
      linarith
    rw [ite_eq_right h1, ite_eq_right (by linarith : ¬M<X)]
    linarith
  rw [ite_eq_right hx, ite_eq_right (by linarith : ¬z+3*δ<X), ite_eq_right (by linarith : ¬M<X),
    sub_zero, abs_of_nonneg hl]
  by_cases he : δ⁻¹ * |Y-X| < 1
  · obtain ⟨_,h4⟩ := hsmall he
    rw [hz _ (by linarith : -z-δ ≤ -Y), Complex.zero_re]
    linarith
  linarith

def reflectSigns (σ x : Cube I) : Cube I := fun i => if σ i then x i else !(x i)

omit [Fintype I] in
lemma bit_reflect (σ x : Cube I) (i : I) :
    bit i (reflectSigns σ x) = bit i σ * bit i x := by
  simp only [bit, reflectSigns]
  cases σ i <;> cases x i <;> norm_num [sgn]

lemma reflect_filter (σ : Cube I) (w b : I → ℝ) (K : Finset (I → ℕ))
    (c : (I → ℕ) → ℝ) (f : ℝ → ℝ) (x : Cube I) :
    parityFilter w b K (fun k => c k * character k σ) f x =
    parityFilter w b K c f (reflectSigns σ x) := by
  unfold parityFilter character
  refine sum_congr rfl fun k _ => ?_
  simp only [bit_reflect, mul_pow, prod_mul_distrib]
  ring

/-- Local analytic target, before filtering. No choice of Fourier cutoff,
Walsh support or Gaussian expectation is part of this condition. -/
def PhaseRow (w b : I → ℝ) (ε R : ℝ) : Prop :=
  ∃ (μ : Measure (I → ℝ)) (_ : IsProbabilityMeasure μ)
      (σ : Cube I) (s a : I → ℝ) (Y D : Cube I → ℝ),
    (∀ i, 0 ≤ a i ∧ a i < 1) ∧
    (∑ i, (s i - coordS b i) * normWeight w b i ≤ ε) ∧
    (∀ x, 0 ≤ D x ∧ D x ≤ 1) ∧
    weighted b (fun x => 1-D x) ≤ ε ∧
    weighted b (fun x => |Y x - physical w b x|) ≤ ε ∧
    ∀ x t, |t| ≤ R →
      ‖meanPacket μ id (normWeight w b) s a (reflectSigns σ x) t - D x * cis (-Y x*t)‖ ≤ ε

private lemma phaseRow_filter {w b : I → ℝ} (hw : ∀ i, 0 < w i)
    (hb : ∀ i, |b i| ≤ 1) (hT : 0 < totalT w b)
    {z δ M η ε R : ℝ} (hd : 0 < δ) (hm : z+3*δ < M) (hη : 0 < η)
    (he : 0 < ε) (hed : ε ≤ δ) (hsmall : ε + δ⁻¹ * ε ≤ η/4)
    {g : ℝ → ℂ} (hg : Integrable g) (hz : ∀ y, -z-δ ≤ y → synthesis g y = 0)
    (hr : ∀ y, 0 ≤ (synthesis g y).re ∧ (synthesis g y).re ≤ 1)
    (hone : ∀ y, z+2*δ ≤ y → y ≤ M+δ → synthesis g (-y) = 1)
    (ht : ε * (∫ t, ‖g t‖) + 2 * (∫ t, if R < |t| then ‖g t‖ else 0) ≤ η/4)
    (hwin : weighted b (fun x => above z (physical w b x)) -
      weighted b (fun x => above (z+3*δ) (physical w b x)) +
      weighted b (fun x => above M (physical w b x)) < η/2)
    (hp : PhaseRow w b ε R) :
    ∃ (K : Finset (I → ℕ)) (c : (I → ℕ) → ℝ) (f : ℝ → ℝ),
      (∀ y, -z ≤ y → f y = 0) ∧
      let ψ := parityFilter w b K c f
      (∀ x, -η ≤ ψ x ∧ ψ x ≤ 1+η) ∧
      weighted b (fun x => |ψ x - above z (physical w b x)|) ≤ η := by
  obtain ⟨μ,hμ,σ,s,a,Y,D,ha,hs,hD,hD',hY,hcmp⟩ := hp
  have hU : ∀ i, Measurable (fun u : I → ℝ => id u i) := fun i => measurable_pi_apply i
  obtain ⟨K,c,f,hf,hK⟩ := test_is_parityFilter (μ := μ) hw hT s a ha hU hg hz (hs.trans hed)
  refine ⟨K,fun k => c k * character k σ,f,hf,?_⟩
  let ψ := parityFilter w b K (fun k => c k * character k σ) f
  let F := fun x => (synthesis g (-Y x)).re
  let X := physical w b
  have he' (x : Cube I) : |ψ x - D x * F x| ≤ η/4 := by
    unfold ψ
    rw [reflect_filter, hK]
    have hD1 : |D x| ≤ 1 := by rw [abs_of_nonneg (hD x).1]; exact (hD x).2
    exact (test_compare μ hU _ _ _ ha hg _ hD1 he.le (hcmp x)).trans ht
  constructor
  · intro x
    have h1 : 0 ≤ D x * F x := mul_nonneg (hD x).1 (hr _).1
    have h2 : D x * F x ≤ 1 := (mul_le_of_le_one_left (hr _).1 (hD x).2).trans (hr _).2
    obtain ⟨h3,h4⟩ := abs_le.mp (he' x)
    constructor <;> linarith
  have hpoint (x : Cube I) : |ψ x - above z (X x)| ≤ η/4 + (1-D x) +
      (above z (X x) - above (z+3*δ) (X x) + above M (X x) + δ⁻¹ * |Y x-X x|) := by
    have hdf : |D x * F x - F x| ≤ 1-D x := by
      rw [abs_sub_comm, show F x - D x * F x = (1-D x)*F x by ring, abs_mul,
        abs_of_nonneg (sub_nonneg.mpr (hD x).2), abs_of_nonneg (hr _).1]
      exact mul_le_of_le_one_right (sub_nonneg.mpr (hD x).2) (hr _).2
    exact (abs_sub_le _ (F x) _).trans (add_le_add
      ((abs_sub_le _ (D x * F x) _).trans (add_le_add (he' x) hdf))
      (cut_error hd hm hz hr hone _ _))
  refine (weighted_mono hb hpoint).trans ?_
  rw [weighted_add, weighted_add, weighted_const, weighted_add, weighted_add, weighted_sub,
    weighted_sub, weighted_scale]
  rw [weighted_sub] at hD'
  have hY' := mul_le_mul_of_nonneg_left hY (inv_nonneg.mpr hd.le)
  unfold X
  linarith

/-- The entire lower test follows from uniform phase approximation on
bounded frequencies and small attenuation/displacement under the product law. -/
theorem hasTailFilters_of_phase {A : ℕ → Type} [∀ n, Fintype (A n)]
    {w b : ∀ n, A n → ℝ} (h : LawL w b) (hw : ∀ n i, 0 < w n i)
    (hb : ∀ n i, |b n i| ≤ 1) (hT : ∀ n, 0 < totalT (w n) (b n))
    (hp : ∀ ε R : ℝ, 0 < ε → 0 < R → ∀ᶠ n in atTop, PhaseRow (w n) (b n) ε R)
    (z : ℝ) : HasTailFilters w b z := by
  intro η hη
  obtain ⟨δ,M,hd,hm,hwnd⟩ := tail_window z (show 0 < η/2 by positivity)
  obtain ⟨g,hg,hz,hr,hone⟩ := exists_cutoff z hd (M := M+δ) (by linarith)
  obtain ⟨R,hR,ht⟩ := cutoff_tail hg (show 0 < η/16 by positivity)
  let L := ∫ t, ‖g t‖
  have hl : 0 ≤ L := integral_nonneg (fun _ => norm_nonneg _)
  let ε := min δ ((η/8)/(1+δ⁻¹+L))
  have he : 0 < ε := by unfold ε; positivity
  have he' := (le_div_iff₀ (show 0 < 1+δ⁻¹+L by positivity)).mp
    (show ε ≤ η/8/(1+δ⁻¹+L) from min_le_right _ _)
  have hsmall : ε + δ⁻¹*ε ≤ η/4 := by nlinarith [mul_nonneg he.le hl]
  have ht' : ε*L + 2*(∫ t, if R < |t| then ‖g t‖ else 0) ≤ η/4 := by
    nlinarith [mul_nonneg he.le (inv_nonneg.mpr hd.le)]
  have hlim := ((h.physical_tail hw hb hT z).sub (h.physical_tail hw hb hT (z+3*δ))).add
    (h.physical_tail hw hb hT M)
  filter_upwards [hp ε R he hR, hlim.eventually (gt_mem_nhds hwnd)] with n hn hwin
  exact phaseRow_filter (hw n) (hb n) (hT n) hd hm hη he (min_le_left _ _) hsmall hg hz hr hone ht' hwin hn

#check test_expansion
#print axioms test_expansion
#check hasTailFilters_of_phase
#print axioms hasTailFilters_of_phase

/-! ### Regularizing exceptional coordinates in the original product space -/

def bad (h b : I → ℝ) (δ : ℝ) := univ.filter fun i => δ * coordS b i < h i

def exceptional (h b : I → ℝ) (δ : ℝ) := ∑ i ∈ bad h b δ, h i ^ 2 * b i ^ 2

omit [Fintype I] in
lemma coord_spec {b : I → ℝ} (hb : ∀ i, |b i| ≤ 1) (i : I) :
    0 ≤ coordS b i ∧ coordS b i ≤ 1 ∧ coordS b i ^ 2 = 1 - b i ^ 2 := by
  have ht := sq_le_sq.mpr (show |b i| ≤ |(1:ℝ)| by simpa using hb i)
  exact ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr (by nlinarith), Real.sq_sqrt (by nlinarith)⟩

/-- On exceptional sites use a fair factor for `h > δ/2`, and otherwise
lift `s` to `h/δ`. Fair sites have identically constant packets. -/
def lifted (h b : I → ℝ) (δ : ℝ) (i : I) : ℝ :=
  if δ * coordS b i < h i then
    if δ / 2 < h i then 1 else h i / δ
  else coordS b i

def softened (h b : I → ℝ) (δ : ℝ) (i : I) : ℝ :=
  Real.sqrt (1 - lifted h b δ i ^ 2)

def signs (b : I → ℝ) : Cube I := fun i => decide (0 ≤ b i)

omit [Fintype I] in
lemma signs_mul (b : I → ℝ) (i : I) : bit i (signs b) * b i = |b i| := by
  by_cases h : 0 ≤ b i
  · simp [signs, bit, sgn, h, abs_of_nonneg h]
  · simp [signs, bit, sgn, h, abs_of_neg (lt_of_not_ge h)]

omit [Fintype I] in
lemma lifted_bounds {h b : I → ℝ} (hh : ∀ i, 0 < h i) (hb : ∀ i, |b i| ≤ 1)
    {δ : ℝ} (hd : 0 < δ) (i : I) :
    coordS b i ≤ lifted h b δ i ∧ 0 < lifted h b δ i ∧ lifted h b δ i ≤ 1 ∧
      (lifted h b δ i = 1 ∨ h i ≤ δ * lifted h b δ i) := by
  obtain ⟨hs,hs',_⟩ := coord_spec hb i
  unfold lifted
  split
  · next hi =>
    split
    · exact ⟨hs', zero_lt_one, le_rfl, Or.inl rfl⟩
    · next hj =>
      exact ⟨(le_div_iff₀ hd).mpr (by linarith), div_pos (hh i) hd,
        (div_le_one hd).mpr (by linarith), Or.inr (by rw [mul_div_cancel₀ _ hd.ne'])⟩
  · next hi =>
    exact ⟨le_rfl, pos_of_mul_pos_right ((hh i).trans_le (not_lt.mp hi)) hd.le, hs',
      Or.inr (not_lt.mp hi)⟩

omit [Fintype I] in
lemma softened_bounds {h b : I → ℝ} (hh : ∀ i, 0 < h i) (hb : ∀ i, |b i| ≤ 1)
    {δ : ℝ} (hd : 0 < δ) (i : I) :
    let c := softened h b δ
    0 ≤ c i ∧ c i ≤ |b i| ∧ c i < 1 ∧ coordS c i = lifted h b δ i ∧
      (c i = 0 ∨ h i ≤ δ * coordS c i) := by
  intro c
  obtain ⟨h1,h2,h3,h4⟩ := lifted_bounds hh hb hd i
  obtain ⟨hs,_,hs'⟩ := coord_spec hb i
  have hc : c i ^ 2 = 1 - lifted h b δ i ^ 2 := Real.sq_sqrt (by nlinarith)
  have hc' : 0 ≤ c i := Real.sqrt_nonneg _
  have he : coordS c i = lifted h b δ i := by
    unfold coordS
    rw [hc, sub_sub_cancel, Real.sqrt_sq h2.le]
  refine ⟨hc', ?_, ?_, he, ?_⟩
  · nlinarith [sq_abs (b i), abs_nonneg (b i)]
  · nlinarith [sq_pos_of_pos h2]
  · rw [he]
    exact h4.imp_left fun hi => by nlinarith

omit [Fintype I] in
lemma site_cost {h b : I → ℝ} (hh : ∀ i, 0 < h i) (hb : ∀ i, |b i| ≤ 1)
    {δ : ℝ} (hd : 0 < δ) (i : I) (hi : δ * coordS b i < h i) :
    (lifted h b δ i - coordS b i) * h i ≤ (2/δ)*(h i ^ 2 * b i ^ 2) ∧
    (softened h b δ i ≠ 0 → |b i| - softened h b δ i ≤ (4/δ^2)*(h i ^ 2*b i ^ 2)) := by
  obtain ⟨hs,hs',hsq⟩ := coord_spec hb i
  have hp := hh i
  have hl : lifted h b δ i = if δ/2 < h i then 1 else h i/δ := by
    unfold lifted; rw [ite_eq_left hi]
  by_cases ht : δ/2 < h i
  · rw [ite_eq_left ht] at hl
    rw [hl]
    constructor
    · have hle : 1-coordS b i ≤ b i ^ 2 := by nlinarith
      calc _ ≤ b i^2*h i := mul_le_mul_of_nonneg_right hle hp.le
           _ ≤ (2/δ)*(h i ^ 2 * b i ^ 2) := by
             field_simp
             nlinarith [mul_le_mul_of_nonneg_right (show δ ≤ 2*h i by linarith) (sq_nonneg (b i))]
    · unfold softened
      simp [hl]
  rw [ite_eq_right ht] at hl
  have hs1 : coordS b i ≤ 1/2 := le_of_mul_le_mul_left (by linarith) hd
  have hb1 : 1/2 ≤ b i ^ 2 := by nlinarith
  constructor
  · calc _ ≤ h i/δ*h i := mul_le_mul_of_nonneg_right (by rw [hl]; linarith) hp.le
         _ ≤ _ := by
           field_simp
           nlinarith
  · intro _
    have hsq' : softened h b δ i ^2 = 1-(h i/δ)^2 := by
      unfold softened
      rw [hl, Real.sq_sqrt]
      have hv : h i/δ ≤ 1 := (div_le_one hd).mpr (by linarith)
      nlinarith [div_pos hp hd]
    have hnn : 0 ≤ softened h b δ i := Real.sqrt_nonneg _
    calc |b i| - softened h b δ i ≤ (h i/δ)^2 := by
           nlinarith [hb i, sq_nonneg (h i/δ)]
         _ ≤ _ := by
           field_simp
           nlinarith

lemma center_shift {h b : I → ℝ} (hh : ∀ i, 0 < h i) (hb : ∀ i, |b i| ≤ 1)
    {δ : ℝ} (hd : 0 < δ) :
    ∑ i, (lifted h b δ i - coordS b i) * h i ≤ 2/δ * exceptional h b δ := by
  unfold exceptional bad
  rw [sum_filter, mul_sum]
  refine sum_le_sum fun i _ => ?_
  split
  · next hi => exact (site_cost hh hb hd i hi).1
  · next hi => simp [lifted, hi]

lemma weighted_abs_le {b : I → ℝ} (hb : ∀ i, |b i| ≤ 1) (f : Cube I → ℝ) :
    weighted b (fun x => |f x|) ≤ Real.sqrt (weighted b (fun x => f x ^ 2)) := by
  let m := weighted b (fun x => |f x|)
  have h := weighted_mono hb (f := fun _ => 0)
    (g := fun x => f x ^ 2 - 2*m*|f x| + m^2) (fun x => by
      nlinarith [sq_nonneg (|f x|-m), sq_abs (f x)])
  rw [weighted_const, weighted_add, weighted_const, weighted_sub, weighted_scale] at h
  apply Real.le_sqrt_of_sq_le
  unfold m at h
  linarith

lemma weighted_sum {J : Type*} (b : I → ℝ) (u : Finset J) (f : J → Cube I → ℝ) :
    weighted b (fun x => ∑ i ∈ u, f i x) = ∑ i ∈ u, weighted b (f i) := by
  simp only [weighted, mul_sum, unifAvg_sum]

lemma centered_cov {b : I → ℝ} (hb : ∀ i, |b i| ≤ 1) (q : I → ℝ) (i j : I)
    [DecidableEq I] :
    weighted b (fun x => ((bit i x-b i)*q i) * ((bit j x-b j)*q j)) =
      if i = j then q i ^ 2 * coordS b i ^ 2 else 0 := by
  let g := fun k (y : Bool) => (sgn y-b k)*q k
  let f := fun k (y : Bool) => (1+b k*sgn y) *
    ((if i=k then g k y else 1)*(if j=k then g k y else 1))
  have he : weighted b (fun x => ((bit i x-b i)*q i) * ((bit j x-b j)*q j)) =
      unifAvg (fun x => ∏ k, f k (x k)) := by
    unfold weighted
    simp only [f, prod_mul_distrib, Fintype.prod_ite_eq]
    rfl
  rw [he, unifAvg_prod_factor_real]
  split
  · next hij =>
    subst j
    rw [prod_eq_single i]
    · simp [f, g, sgn, (coord_spec hb i).2.2]; ring
    · intro k _ hk
      simp [f, Ne.symm hk, sgn]; ring
    · simp
  · next hij =>
    apply prod_eq_zero (mem_univ i)
    simp [f,g, Ne.symm hij, sgn]; ring

lemma weighted_variance {b : I → ℝ} (hb : ∀ i, |b i| ≤ 1) (q : I → ℝ) :
    weighted b (fun x => (∑ i, (bit i x - b i) * q i)^2) =
      ∑ i, q i ^ 2 * coordS b i ^ 2 := by
  classical
  simp only [sq, sum_mul, mul_sum, weighted_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [centered_cov hb q, sum_ite_eq', mem_univ, ite_true, sq]

def linear (h b : I → ℝ) (x : Cube I) : ℝ :=
  ∑ i, (bit i x - b i) * (h i*b i / coordS b i)

def slope (h b : I → ℝ) (δ : ℝ) (i : I) : ℝ :=
  (h i * softened h b δ i / lifted h b δ i) * bit i (signs b)

def biasShift (h b : I → ℝ) (δ : ℝ) (i : I) : ℝ :=
  (|b i|-softened h b δ i) * (h i * softened h b δ i / lifted h b δ i)

omit [Fintype I] in
lemma site_shift {h b : I → ℝ} (hh : ∀ i, 0 < h i) (hb : ∀ i, |b i| ≤ 1)
    {δ : ℝ} (hd : 0 < δ) (i : I) :
    0 ≤ biasShift h b δ i ∧ biasShift h b δ i ≤ 2*((lifted h b δ i - coordS b i)*h i) := by
  obtain ⟨hc,hc',_,hcS,_⟩ := softened_bounds hh hb hd i
  obtain ⟨hs,hs',hsq⟩ := coord_spec hb i
  obtain ⟨hL,hL',_⟩ := lifted_bounds hh hb hd i
  have he : softened h b δ i ^ 2 = 1 - lifted h b δ i ^ 2 := by
    have hl := (lifted_bounds hh hb hd i).2.2.1
    exact Real.sq_sqrt (by nlinarith)
  unfold biasShift
  have hp := hh i
  constructor
  · exact mul_nonneg (sub_nonneg.mpr hc') (by positivity)
  rw [← mul_div_assoc, div_le_iff₀ hL']
  have h1 : (|b i|-softened h b δ i)*softened h b δ i ≤
      2*(lifted h b δ i - coordS b i)*lifted h b δ i := by
    nlinarith [sq_abs (b i), mul_nonneg (sub_nonneg.mpr hc') (abs_nonneg (b i)),
      sq_nonneg (lifted h b δ i - coordS b i)]
  linarith [mul_le_mul_of_nonneg_right h1 hp.le]

omit [Fintype I] in
lemma slope_eq {h b : I → ℝ} (hb : ∀ i, |b i| ≤ 1)
    {δ : ℝ} (i : I) (hi : ¬δ*coordS b i < h i) :
    slope h b δ i = h i*b i / coordS b i := by
  have hl : lifted h b δ i = coordS b i := by simp [lifted,hi]
  have hc : softened h b δ i = |b i| := by
    unfold softened
    rw [hl, (coord_spec hb i).2.2, sub_sub_cancel, Real.sqrt_sq_eq_abs]
  have he : bit i (signs b) ^ 2 = 1 := by
    unfold bit
    cases signs b i <;> norm_num [sgn]
  have hs : |b i| * bit i (signs b) = b i := by
    rw [← signs_mul]
    linear_combination b i * he
  unfold slope
  rw [hl,hc,div_mul_eq_mul_div,mul_assoc,hs]

omit [Fintype I] in
lemma slope_var {h b : I → ℝ} (hh : ∀ i, 0 < h i) (hb : ∀ i, |b i| ≤ 1)
    {δ : ℝ} (hd : 0 < δ) (i : I) :
    (slope h b δ i - h i*b i / coordS b i)^2 * coordS b i ^ 2 ≤ h i ^ 2 * b i ^ 2 := by
  obtain ⟨hc,hc',_,_⟩ := softened_bounds hh hb hd i
  obtain ⟨hs,_,_⟩ := coord_spec hb i
  obtain ⟨hL,hL',_⟩ := lifted_bounds hh hb hd i
  have hp := hh i
  by_cases ht : coordS b i = 0
  · rw [ht, zero_pow (by decide : 2 ≠ 0), mul_zero]
    positivity
  have he : bit i (signs b) ^ 2 = 1 := by
    unfold bit
    cases signs b i <;> norm_num [sgn]
  have hq : 0 ≤ h i * softened h b δ i / lifted h b δ i * coordS b i := by positivity
  have hu : h i * softened h b δ i / lifted h b δ i * coordS b i ≤ h i * |b i| := by
    refine (mul_le_mul_of_nonneg_left hL (by positivity :
      0 ≤ h i * softened h b δ i / lifted h b δ i)).trans ?_
    rw [div_mul_cancel₀ _ hL'.ne']
    exact mul_le_mul_of_nonneg_left hc' hp.le
  rw [← mul_pow, sub_mul, div_mul_cancel₀ _ ht, ← one_mul ((_*_ - _) ^ 2), ← he, ← mul_pow]
  have h1 : bit i (signs b) * (slope h b δ i * coordS b i - h i*b i) =
      h i * softened h b δ i / lifted h b δ i * coordS b i - h i * |b i| := by
    unfold slope
    rw [← signs_mul]
    linear_combination h i * softened h b δ i / lifted h b δ i * coordS b i * he
  rw [h1, ← mul_pow, sq_le_sq, abs_mul, abs_of_pos hp, abs_of_nonpos (sub_nonpos.mpr hu)]
  linarith

lemma linear_displacement {h b : I → ℝ} (hh : ∀ i, 0 < h i) (hb : ∀ i, |b i| ≤ 1)
    {δ : ℝ} (hd : 0 < δ) :
    weighted b (fun x => |linear h (softened h b δ) (reflectSigns (signs b) x) - linear h b x|) ≤
      Real.sqrt (exceptional h b δ) + 2 * (2/δ * exceptional h b δ) := by
  let q := fun i => slope h b δ i - h i*b i / coordS b i
  let f := fun x => ∑ i, (bit i x-b i) * q i
  have hvar : weighted b (fun x => f x ^ 2) ≤ exceptional h b δ := by
    unfold f exceptional bad
    rw [weighted_variance hb q,sum_filter]
    refine sum_le_sum fun i _ => ?_
    split
    · exact slope_var hh hb hd i
    · next hi => simp [q, slope_eq hb i hi]
  have hshift : (∑ i, biasShift h b δ i) ≤ 2 * (2/δ * exceptional h b δ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (center_shift hh hb hd) (by norm_num : (0:ℝ) ≤ 2))
    rw [mul_sum]
    exact sum_le_sum fun i _ => (site_shift hh hb hd i).2
  have he (x : Cube I) : linear h (softened h b δ) (reflectSigns (signs b) x) -
      linear h b x = f x + ∑ i, biasShift h b δ i := by
    unfold linear f
    rw [← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold q slope biasShift
    rw [bit_reflect, (softened_bounds hh hb hd i).2.2.2.1, ← signs_mul]
    ring
  refine le_trans (weighted_mono hb (g := fun x => |f x| + ∑ i, biasShift h b δ i) fun x => ?_) ?_
  · rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (sum_nonneg fun i _ => (site_shift hh hb hd i).1)]
  rw [weighted_add, weighted_const]
  exact add_le_add ((weighted_abs_le hb f).trans (Real.sqrt_le_sqrt hvar)) hshift

lemma weighted_reflect (b : I → ℝ) (f : Cube I → ℝ) :
    weighted b (fun x => f (reflectSigns (signs b) x)) = weighted (fun i => |b i|) f := by
  let e : Equiv (Cube I) (Cube I) := Function.Involutive.toPerm (reflectSigns (signs b))
    (by intro x; ext i; simp only [reflectSigns]; cases signs b i <;> simp)
  have hden (x : Cube I) :
      prodDensity (fun i => |b i|) (reflectSigns (signs b) x) = prodDensity b x := by
    refine prod_congr rfl fun i _ => ?_
    have he : bit i (signs b) ^ 2 = 1 := by
      unfold bit
      cases signs b i <;> norm_num [sgn]
    dsimp only
    rw [bit_reflect, ← signs_mul]
    linear_combination b i * bit i x * he
  unfold weighted unifAvg
  congr 1
  exact Fintype.sum_equiv e _ _ (fun x => by
    change _ = prodDensity _ (reflectSigns (signs b) x) * _
    rw [hden]
    rfl)

lemma density_difference {b c : I → ℝ} (hb : ∀ i, |b i| ≤ 1) (hc : ∀ i, |c i| ≤ 1) :
    unifAvg (fun x => |prodDensity b x - prodDensity c x|) ≤ ∑ i, |b i-c i| := by
  classical
  let p := fun (s : Finset I) (i : I) => if i ∈ s then b i else c i
  have hstep (s : Finset I) (i : I) (hi : i ∉ s) :
      unifAvg (fun x => |prodDensity (p (insert i s)) x - prodDensity (p s) x|) = |b i-c i| := by
    let r := fun j => if i = j then 0 else p s j
    have hr (j : I) : |r j| ≤ 1 := by
      unfold r p
      split
      · norm_num
      split
      · exact hb j
      · exact hc j
    have he (x : Cube I) :
        |prodDensity (p (insert i s)) x - prodDensity (p s) x| = |b i-c i| * prodDensity r x := by
      have hprod (a : I → ℝ) (ha : ∀ j, j ≠ i → a j = r j) :
          prodDensity a x = (1 + a i * bit i x) * prodDensity r x := by
        unfold prodDensity
        rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase univ
          (fun j => 1 + r j * bit j x) (mem_univ i)]
        have hri : r i = 0 := by simp [r]
        rw [hri, zero_mul, add_zero, one_mul]
        exact congrArg _ (prod_congr rfl fun j hj => by rw [ha j (mem_erase.mp hj).1])
      rw [hprod (p (insert i s)) (by intro j hj; simp [r,p,hj,Ne.symm hj]),
        hprod (p s) (by intro j hj; simp [r,Ne.symm hj]), ← sub_mul, abs_mul,
        abs_of_nonneg (prodDensity_nonneg hr x)]
      congr 1
      have h1 : p (insert i s) i = b i := by simp [p]
      have h2 : p s i = c i := by simp [p,hi]
      rw [h1,h2,add_sub_add_left_eq_sub,← sub_mul,abs_mul]
      unfold bit
      cases x i <;> simp [sgn]
    simp_rw [he, unifAvg_mul_left, unifAvg_prodDensity, mul_one]
  have he (s : Finset I) : unifAvg (fun x => |prodDensity (p s) x - prodDensity c x|) ≤
      ∑ i ∈ s, |b i-c i| := by
    induction s using Finset.induction_on with
    | empty =>
      have hn : p ∅ = c := by ext; simp [p]
      simp only [hn, sub_self, abs_zero, unifAvg_const, sum_empty, le_refl]
    | insert i s hi ih =>
      refine (unifAvg_mono (fun x => abs_sub_le _ (prodDensity (p s) x) _)).trans ?_
      rw [unifAvg_add, hstep s i hi, sum_insert hi]
      exact add_le_add le_rfl ih
  simpa [p] using he univ

lemma weighted_change {b c : I → ℝ} (hb : ∀ i, |b i| ≤ 1) (hc : ∀ i, |c i| ≤ 1)
    {f : Cube I → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    weighted b f ≤ weighted c f + ∑ i, |b i-c i| := by
  rw [← sub_le_iff_le_add', weighted, weighted, ← unifAvg_sub]
  refine (unifAvg_mono ?_).trans (density_difference hb hc)
  intro x
  rw [← sub_mul]
  exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hf x))

/-- A bounded statistic insensitive to the fair factors transfers between
the softened and original laws. Large fair-factor replacements need no TV estimate. -/
lemma softened_expectation {h b : I → ℝ} (hh : ∀ i, 0 < h i) (hb : ∀ i, |b i| ≤ 1)
    {δ : ℝ} (hd : 0 < δ) {f : Cube I → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (hf' : ∀ x y, (∀ i, softened h b δ i ≠ 0 → x i = y i) → f x = f y) :
    weighted b (fun x => f (reflectSigns (signs b) x)) ≤ weighted (softened h b δ) f +
      4/δ^2 * exceptional h b δ := by
  classical
  let c := softened h b δ
  let d := fun i => if c i = 0 then |b i| else c i
  have hd' (i : I) : |d i| ≤ 1 := by
    unfold d
    split
    · simpa using hb i
    · rw [abs_of_nonneg (softened_bounds hh hb hd i).1]
      exact (softened_bounds hh hb hd i).2.1.trans (hb i)
  have hv : ∑ i, abs (|b i|-d i) ≤ 4/δ^2 * exceptional h b δ := by
    unfold exceptional bad
    rw [sum_filter, mul_sum]
    refine sum_le_sum fun i _ => ?_
    unfold d
    split
    · simp only [sub_self,abs_zero]
      split <;> positivity
    · next hci =>
      rw [abs_of_nonneg (sub_nonneg.mpr (softened_bounds hh hb hd i).2.1)]
      split
      · next hi => exact (site_cost hh hb hd i hi).2 hci
      · next hi =>
        have h1 : c i = |b i| := by
          unfold c softened
          have hl : lifted h b δ i = coordS b i := by simp [lifted,hi]
          rw [hl, (coord_spec hb i).2.2, sub_sub_cancel, Real.sqrt_sq_eq_abs]
        rw [show softened h b δ i = |b i| from h1,sub_self,mul_zero]
  have he : weighted d f = weighted c f := by
    let g := fun (x : Cube I) (i : I) => if c i = 0 then true else x i
    let t := fun (x y : Cube I) (i : I) => if c i = 0 then y i else x i
    have he2 (p : I → ℝ) : weighted p f =
        unifAvg (fun x => f (g x) * ∏ i, if c i = 0 then 1 else 1+p i*bit i x) := by
      have hs (x : Cube I) : unifAvg (fun y => prodDensity p (t x y)) =
          ∏ i, if c i = 0 then 1 else 1+p i*bit i x := by
        let a := fun i (v : Bool) => 1+p i*sgn (if c i = 0 then v else x i)
        change unifAvg (fun y => ∏ i, a i (y i)) = _
        rw [unifAvg_prod_factor_real]
        refine prod_congr rfl fun i _ => ?_
        unfold a
        by_cases hi : c i = 0
        · simp [hi,sgn]; ring
        · simp only [hi, ite_false, bit]; ring
      let F := fun x y => prodDensity p (t x y)*f (t x y)
      have hf1 (x : Cube I) : unifAvg (F x) =
          f (g x) * ∏ i, if c i = 0 then 1 else 1+p i*bit i x := by
        have hxy (y : Cube I) : f (t x y) = f (g x) :=
          hf' _ _ fun i hi => by simp [t,g,show c i ≠ 0 from hi]
        unfold F
        simp_rw [hxy,mul_comm _ (f (g x)),unifAvg_mul_left,hs]
      simp_rw [← hf1]
      let e : Equiv (Cube I × Cube I) (Cube I × Cube I) :=
        Function.Involutive.toPerm (fun q => (t q.1 q.2,t q.2 q.1))
          (by intro q; ext i <;> simp only [t] <;> split <;> rfl)
      have heq : ∑ x, ∑ y, F x y = ∑ x : Cube I, ∑ _ : Cube I, prodDensity p x * f x := by
        have hs' := Fintype.sum_equiv e
          (fun q => F q.1 q.2) (fun q => prodDensity p q.1 * f q.1) (fun _ => rfl)
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hs'
        exact hs'
      conv_lhs =>
        unfold weighted
        arg 1
        ext x
        rw [← unifAvg_const (I := I) (prodDensity p x * f x)]
      unfold unifAvg
      simp only [smul_eq_mul, ← mul_sum, heq]
    rw [he2, he2]
    congr 1
    ext x
    congr 1
    refine prod_congr rfl fun i _ => ?_
    by_cases hci : c i = 0 <;> simp [d,hci]
  rw [weighted_reflect]
  refine (weighted_change (b := fun i => |b i|) (fun i => by simpa using hb i) hd' hf).trans ?_
  rw [he]
  exact add_le_add le_rfl hv

/-! ### Reduction to the regular finite-dimensional phase estimate -/

/-- The Blaschke parameter for a nonnegative bias. -/
def parameter (c : I → ℝ) (i : I) := c i / (1 + coordS c i)

omit [Fintype I] in
lemma parameter_bounds {c : I → ℝ} (hc : ∀ i, 0 ≤ c i ∧ c i < 1) (i : I) :
    0 ≤ parameter c i ∧ parameter c i < 1 := by
  have hs : 0 ≤ coordS c i := Real.sqrt_nonneg _
  exact ⟨div_nonneg (hc i).1 (by positivity), (div_lt_one (by positivity)).mpr
    (by linarith [(hc i).2])⟩

/-- The remaining bounded-frequency estimate concerns only nonnegative
biases, no deterministic sites, and uniformly small active ratios.
The distribution of phase shifts need not factor over coordinates. -/
def RegularPhase : Prop :=
  ∀ ε R : ℝ, 0 < ε → 0 < R → ∃ δ : ℝ, 0 < δ ∧
    ∀ (J : Type) [Fintype J] (h c : J → ℝ),
      (∀ i, 0 < h i) → (∀ i, 0 ≤ c i ∧ c i < 1) →
      (∀ i, c i = 0 ∨ h i ≤ δ * coordS c i) → ∑ i, h i ^ 2 * c i ^ 2 ≤ 1 →
      ∃ (μ : Measure (J → ℝ)) (_ : IsProbabilityMeasure μ) (D : Cube J → ℝ),
        (∀ x, 0 ≤ D x ∧ D x ≤ 1) ∧
        (∀ x y, (∀ i, c i ≠ 0 → x i = y i) → D x = D y) ∧
        weighted c (fun x => 1-D x) ≤ ε ∧
        ∀ x t, |t| ≤ R →
          ‖meanPacket μ id h (coordS c) (parameter c) x t - D x * cis (-linear h c x*t)‖ ≤ ε

theorem phaseRow_of_regular {A : ℕ → Type} [∀ n, Fintype (A n)]
    {w b : ∀ n, A n → ℝ} (h : LawL w b) (hw : ∀ n i, 0 < w n i)
    (hb : ∀ n i, |b n i| ≤ 1) (hT : ∀ n, 0 < totalT (w n) (b n))
    (hp : RegularPhase) (ε R : ℝ) (hε : 0 < ε) (hR : 0 < R) :
    ∀ᶠ n in atTop, PhaseRow (w n) (b n) ε R := by
  obtain ⟨δ,hd,hr⟩ := hp (ε/2) R (by positivity) hR
  let H := fun n => normWeight (w n) (b n)
  let e := fun n => exceptional (H n) (b n) δ
  have he : Tendsto e atTop (𝓝 0) := h δ hd
  have he1 : Tendsto (fun n => 2/δ * e n) atTop (𝓝 0) := by
    simpa using he.const_mul (2/δ)
  have he2 : Tendsto (fun n => 4/δ^2 * e n) atTop (𝓝 0) := by
    simpa using he.const_mul (4/δ^2)
  have he3 : Tendsto (fun n => Real.sqrt (e n) + 2*(2/δ * e n)) atTop (𝓝 0) := by
    simpa using he.sqrt.add (he1.const_mul 2)
  filter_upwards [he1.eventually (gt_mem_nhds hε),
    he2.eventually (gt_mem_nhds (show 0 < ε/2 by positivity)),
    he3.eventually (gt_mem_nhds hε)] with n hn1 hn2 hn3
  have hh (i : A n) : 0 < H n i := div_pos (hw n i) (hT n)
  let c := softened (H n) (b n) δ
  have hs := softened_bounds hh (hb n) hd
  have hc (i : A n) : 0 ≤ c i ∧ c i < 1 := ⟨(hs i).1, (hs i).2.2.1⟩
  have hv : ∑ i, H n i ^ 2 * c i ^ 2 ≤ 1 := by
    rw [← normWeight_variance (hT n)]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [sq_le_sq, abs_of_nonneg (hc i).1]
    exact (hs i).2.1
  obtain ⟨μ,hμ,D,hD,hD0,hD1,hcmp⟩ := hr (A n) (H n) c hh hc
    (fun i => (hs i).2.2.2.2) hv
  let flip := reflectSigns (signs (b n))
  refine ⟨μ,hμ,signs (b n),coordS c,parameter c,fun x => linear (H n) c (flip x),
    fun x => D (flip x),parameter_bounds hc,?_,fun x => hD (flip x),?_,?_,?_⟩
  · have hl : coordS c = lifted (H n) (b n) δ := funext fun i => (hs i).2.2.2.1
    rw [hl]
    exact (center_shift hh (hb n) hd).trans hn1.le
  · have ht := softened_expectation hh (hb n) hd (f := fun x => 1 - D x)
      (fun x => by rw [abs_of_nonneg (sub_nonneg.mpr (hD x).2)]; linarith [(hD x).1])
      (fun x y heq => by rw [hD0 x y heq])
    exact ht.trans ((add_le_add hD1 hn2.le).trans (by linarith))
  · exact (linear_displacement hh (hb n) hd).trans hn3.le
  · exact fun x t ht => (hcmp (flip x) t ht).trans (by linarith)

theorem hasTailFilters_of_regular {A : ℕ → Type} [∀ n, Fintype (A n)]
    {w b : ∀ n, A n → ℝ} (h : LawL w b) (hw : ∀ n i, 0 < w n i)
    (hb : ∀ n i, |b n i| ≤ 1) (hT : ∀ n, 0 < totalT (w n) (b n))
    (hp : RegularPhase) (z : ℝ) : HasTailFilters w b z :=
  hasTailFilters_of_phase h hw hb hT (phaseRow_of_regular h hw hb hT hp) z

theorem forward_of_regular {A : ℕ → Type} [∀ n, Fintype (A n)]
    {w b : ∀ n, A n → ℝ} (h : LawL w b) (hw : ∀ n i, 0 < w n i)
    (hb : ∀ n i, |b n i| ≤ 1) (hT : ∀ n, 0 < totalT (w n) (b n))
    (hp : RegularPhase) (conv : Convention) (z : ℝ) :
    Tendsto (fun n => approxError conv (w n) (b n)
      (totalS (w n) (b n) + z * totalT (w n) (b n))) atTop
      (𝓝 (limitFactor conv * stdGaussianCDF (-z))) :=
  h.forward_of_tail_filters hw hb hT conv z (hasTailFilters_of_regular h hw hb hT hp z)

/-! ### Symmetric shifts: no independent attenuation hypothesis is needed -/

def differences (ν : Measure (I → ℝ)) : Measure (I → ℝ) :=
  (ν.prod ν).map (Prod.fst - Prod.snd)

omit [Fintype I] in
instance differences_probability (ν : Measure (I → ℝ)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (differences ν) := by
  constructor
  unfold differences
  rw [Measure.map_apply (measurable_fst.sub measurable_snd) MeasurableSet.univ,
    Set.preimage_univ,measure_univ]

def wave (c : I → ℝ) (x : Cube I) (u : I → ℝ) : ℂ := cis (-linear u c x)

lemma wave_measurable (c : I → ℝ) (x : Cube I) : Measurable (wave c x) := by
  unfold wave linear
  fun_prop

lemma wave_integrable (ν : Measure (I → ℝ)) [IsProbabilityMeasure ν]
    (c : I → ℝ) (x : Cube I) : Integrable (wave c x) ν :=
  Integrable.of_bound (wave_measurable c x).aestronglyMeasurable 1
    (ae_of_all _ fun _ => (norm_cis _).le)

def attenuation (ν : Measure (I → ℝ)) (c : I → ℝ) (x : Cube I) : ℝ :=
  Complex.normSq (∫ u, wave c x u ∂ν)

lemma attenuation_range (ν : Measure (I → ℝ)) [IsProbabilityMeasure ν]
    (c : I → ℝ) (x : Cube I) :
    0 ≤ attenuation ν c x ∧ attenuation ν c x ≤ 1 := by
  refine ⟨Complex.normSq_nonneg _, ?_⟩
  have h1 : ‖∫ u, wave c x u ∂ν‖ ≤ 1 := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp only [wave,norm_cis,integral_const,probReal_univ,one_smul]
  unfold attenuation
  rw [Complex.normSq_eq_norm_sq]
  exact pow_le_one₀ (norm_nonneg _) h1

lemma attenuation_invariant (ν : Measure (I → ℝ)) (c : I → ℝ) (x y : Cube I)
    (h : ∀ i, c i ≠ 0 → x i = y i) :
    attenuation ν c x = attenuation ν c y := by
  have he : wave c x = wave c y := by
    ext1 u
    unfold wave linear
    congr 2
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : c i = 0
    · simp [hi]
    · simp only [bit,h i hi]
  rw [attenuation,attenuation,he]

lemma averaged_wave (ν : Measure (I → ℝ)) [IsProbabilityMeasure ν] (c : I → ℝ) (x : Cube I) :
    (∫ u, wave c x u ∂differences ν) = (attenuation ν c x : ℂ) := by
  have he (u v : I → ℝ) : wave c x (u-v) = wave c x u * starRingEnd ℂ (wave c x v) := by
    have h1 : linear (u-v) c x = linear u c x - linear v c x := by
      unfold linear
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by rw [Pi.sub_apply]; ring
    unfold wave
    rw [h1, neg_sub, sub_eq_add_neg, add_comm, cis_add]
    congr 1
    simp [cis, ← Complex.exp_conj]
  unfold differences attenuation
  rw [integral_map (measurable_fst.sub measurable_snd).aemeasurable
    (wave_measurable c x).aestronglyMeasurable]
  simp only [Pi.sub_apply,he]
  rw [integral_prod_mul (wave c x) (fun u => starRingEnd ℂ (wave c x u)),
    integral_conj,Complex.mul_conj]

lemma integral_weighted {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    (c : I → ℝ) {F : Ω → Cube I → ℝ} (hi : ∀ x, Integrable (fun u => F u x) ν) :
    Integrable (fun u => weighted c (F u)) ν ∧
      weighted c (fun x => ∫ u, F u x ∂ν) = ∫ u, weighted c (F u) ∂ν := by
  have h (x : Cube I) (_ : x ∈ univ) := (hi x).const_mul (prodDensity c x)
  unfold weighted unifAvg
  simp only [smul_eq_mul]
  constructor
  · exact (integrable_finsetSum univ h).const_mul _
  · rw [integral_const_mul,integral_finsetSum univ h]
    simp_rw [integral_const_mul]

lemma wave_loss (u : I → ℝ) {c : I → ℝ} (hc : ∀ i, 0 ≤ c i ∧ c i < 1) :
    weighted c (fun x => 2*(1 - (wave c x u).re)) ≤ ∑ i, u i ^ 2 * c i ^ 2 := by
  have hb (i : I) : |c i| ≤ 1 := by rw [abs_of_nonneg (hc i).1]; exact (hc i).2.le
  refine (weighted_mono hb (g := fun x => (linear u c x)^2) (fun x => ?_)).trans_eq ?_
  · rw [wave,cis,mul_comm Complex.I,Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    have he (t : ℝ) : 2*(1-Real.cos t) ≤ t^2 := by
      have hsin : |Real.sin (t/2)| ≤ |t/2| := Real.abs_sin_le_abs
      have hsq := sq_le_sq.mpr hsin
      have hcos := Real.cos_two_mul' (t/2)
      rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hcos
      nlinarith [Real.sin_sq_add_cos_sq (t/2)]
    exact he _
  unfold linear
  rw [weighted_variance hb]
  refine sum_congr rfl fun i _ => ?_
  have h1 : 0 < coordS c i := Real.sqrt_pos_of_pos (by nlinarith [(hc i).1,(hc i).2])
  rw [← mul_pow, div_mul_cancel₀ _ h1.ne', mul_pow]

lemma attenuation_loss (ν : Measure (I → ℝ)) [IsProbabilityMeasure ν] {c : I → ℝ}
    (hc : ∀ i, 0 ≤ c i ∧ c i < 1) {ε : ℝ}
    (he : ∀ᵐ u ∂ν, ∑ i, u i ^ 2 * c i ^ 2 ≤ ε) :
    weighted c (fun x => 1 - attenuation ν c x) ≤ ε := by
  let F := fun u x => 2*(1 - (wave c x u).re)
  have hi (x : Cube I) : Integrable (fun u => F u x) ν :=
    ((integrable_const (1:ℝ)).sub (wave_integrable ν c x).re).const_mul 2
  obtain ⟨hi',havg⟩ := integral_weighted c (F := F) hi
  have hb (i : I) : |c i| ≤ 1 := by rw [abs_of_nonneg (hc i).1]; exact (hc i).2.le
  have hh (x : Cube I) : 1 - attenuation ν c x ≤ ∫ u, F u x ∂ν := by
    have h1 : (∫ u, (wave c x u).re ∂ν) = (∫ u, wave c x u ∂ν).re :=
      integral_re (wave_integrable ν c x)
    have hi1 : Integrable (fun u => (wave c x u).re) ν := (wave_integrable ν c x).re
    unfold F attenuation
    rw [integral_const_mul, integral_sub (integrable_const _) hi1,
      integral_const,probReal_univ,one_smul,h1,Complex.normSq_apply]
    nlinarith [sq_nonneg ((∫ u, wave c x u ∂ν).re-1),
      sq_nonneg (∫ u, wave c x u ∂ν).im]
  refine (weighted_mono hb hh).trans ?_
  rw [havg]
  refine (integral_mono_ae hi' (integrable_const ε) ?_).trans_eq ?_
  · filter_upwards [he] with u hu using (wave_loss u hc).trans hu
  · simp

/-- A sufficient oscillatory-integral estimate. Only the existence of small
shifts and the uniform linearization error are left; no positivity, spectral
support, L¹ approximation or Gaussian limit assumptions enter here. -/
def ShiftComparison : Prop :=
  ∀ ε R : ℝ, 0 < ε → 0 < R → ∃ δ : ℝ, 0 < δ ∧
    ∀ (J : Type) [Fintype J] (h c : J → ℝ),
      (∀ i, 0 < h i) → (∀ i, 0 ≤ c i ∧ c i < 1) →
      (∀ i, c i = 0 ∨ h i ≤ δ * coordS c i) → ∑ i, h i ^ 2 * c i ^ 2 ≤ 1 →
      ∃ (ν : Measure (J → ℝ)) (_ : IsProbabilityMeasure ν),
        (∀ᵐ u ∂ν, ∑ i, u i ^ 2 * c i ^ 2 ≤ ε) ∧
        ∀ x t, |t| ≤ R →
          ‖∫ u, packet h (coordS c) (parameter c) u x t -
            wave c x u * cis (-linear h c x*t) ∂differences ν‖ ≤ ε

theorem regularPhase_of_shifts (hs : ShiftComparison) : RegularPhase := by
  intro ε R hε hR
  obtain ⟨δ,hd,h⟩ := hs ε R hε hR
  refine ⟨δ,hd,?_⟩
  intro J inst a c ha hc hr hv
  obtain ⟨ν,hν,he,hcmp⟩ := h J a c ha hc hr hv
  refine ⟨differences ν,inferInstance,attenuation ν c,attenuation_range ν c,
    attenuation_invariant ν c,attenuation_loss ν hc he,?_⟩
  intro x t ht
  have hi : Integrable (fun u => packet a (coordS c) (parameter c) u x t) (differences ν) := by
    have hm : Measurable (fun u => packet a (coordS c) (parameter c) u x t) := by
      unfold packet blaschke
      fun_prop
    exact Integrable.of_bound hm.aestronglyMeasurable 1
      (ae_of_all _ fun u => (norm_packet _ _ _ _ (parameter_bounds hc) _ _).le)
  have h1 := hcmp x t ht
  rw [integral_sub hi ((wave_integrable (differences ν) c x).mul_const _),integral_mul_const,
    averaged_wave] at h1
  exact h1

theorem forward_of_shifts {A : ℕ → Type} [∀ n, Fintype (A n)]
    {w b : ∀ n, A n → ℝ} (h : LawL w b) (hw : ∀ n i, 0 < w n i)
    (hb : ∀ n i, |b n i| ≤ 1) (hT : ∀ n, 0 < totalT (w n) (b n))
    (hs : ShiftComparison) (conv : Convention) (z : ℝ) :
    Tendsto (fun n => approxError conv (w n) (b n)
      (totalS (w n) (b n) + z * totalT (w n) (b n))) atTop
      (𝓝 (limitFactor conv * stdGaussianCDF (-z))) :=
  forward_of_regular h hw hb hT (regularPhase_of_shifts hs) conv z

#check test_is_parityFilter
#print axioms test_is_parityFilter
#check exists_cutoff
#print axioms exists_cutoff
#check test_compare
#print axioms test_compare
#check averaged_wave
#print axioms averaged_wave
#check attenuation_loss
#print axioms attenuation_loss
#print ShiftComparison
#check forward_of_shifts
#print axioms forward_of_shifts
#check linear_displacement
#print axioms linear_displacement
#check softened_expectation
#print axioms softened_expectation
#check hasTailFilters_of_regular
#print axioms hasTailFilters_of_regular
#check forward_of_regular
#print axioms forward_of_regular
