module
public import CubeDegree
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace PartialComposition.ProductLaw
open Finset MeasureTheory Filter Topology
open scoped Classical Real FourierTransform Convolution

/-! ### Section 1: Product laws, Walsh-Fourier degree, and approximation errors -/

/-- Uniform average over the Boolean cube `Cube I = I → Bool`. -/
def unifAvg {I : Type} [Fintype I] {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f : Cube I → E) : E :=
  ((Fintype.card (Cube I) : ℝ)⁻¹) • ∑ x : Cube I, f x

/-- Walsh character `χ_J(x) = ∏_{i ∈ J} x_i` on the sign cube. -/
def walsh {I : Type} (J : Finset I) (x : Cube I) : ℝ :=
  ∏ i ∈ J, bit i x

/-- Walsh-Fourier coefficient `f̂(J) = E_unif[f · χ_J]`. -/
def walshCoeff {I : Type} [Fintype I] (f : Cube I → ℝ) (J : Finset I) : ℝ :=
  unifAvg (fun x => f x * walsh J x)

/-- Weighted Walsh degree bound: all characters of cost strictly above `d` vanish. -/
def HasWeightedDeg {I : Type} [Fintype I] (w : I → ℝ) (d : ℝ) (f : Cube I → ℝ) : Prop :=
  ∀ J : Finset I, d < ∑ i ∈ J, w i → walshCoeff f J = 0

/-- Product law density `μ(x) = ∏_i (1 + b_i x_i)` relative to uniform measure. -/
def prodDensity {I : Type} [Fintype I] (b : I → ℝ) (x : Cube I) : ℝ :=
  ∏ i : I, (1 + b i * bit i x)

/-- The four approximation conventions: imposing neither, nonnegativity, mass one, or both. -/
inductive Convention where
  | unconstrained
  | nonneg
  | massOne
  | prob
deriving DecidableEq

/-- Feasibility of a real density `f` under a given convention and weighted degree budget `d`. -/
def Feasible {I : Type} [Fintype I] (conv : Convention) (w : I → ℝ) (d : ℝ)
    (f : Cube I → ℝ) : Prop :=
  HasWeightedDeg w d f ∧
  (match conv with
    | .unconstrained => True
    | .nonneg => ∀ x, 0 ≤ f x
    | .massOne => unifAvg f = 1
    | .prob => (∀ x, 0 ≤ f x) ∧ unifAvg f = 1)

/-- Least `ℓ₁` error `E(d)` in approximating the product law under convention `conv`. -/
def approxError {I : Type} [Fintype I] (conv : Convention) (w b : I → ℝ) (d : ℝ) : ℝ :=
  sInf { e : ℝ | ∃ f : Cube I → ℝ, Feasible conv w d f ∧
    e = unifAvg (fun x => |f x - prodDensity b x|) }

/-- Limiting Gaussian multiplier: `1` without mass constraint, `2` with mass one. -/
def limitFactor : Convention → ℝ
  | .unconstrained => 1
  | .nonneg => 1
  | .massOne => 2
  | .prob => 2

/-- Coordinate parameter `s_i = √(1 - b_i²)`. -/
def coordS {I : Type*} (b : I → ℝ) (i : I) : ℝ := Real.sqrt (1 - (b i) ^ 2)

/-- Total weight `W = ∑_i w_i`. -/
def totalW {I : Type*} [Fintype I] (w : I → ℝ) : ℝ := ∑ i : I, w i

/-- Total `R = ∑_i w_i s_i`. -/
def totalR {I : Type*} [Fintype I] (w b : I → ℝ) : ℝ := ∑ i : I, w i * coordS b i

/-- Critical center `S = W - R = ∑_i w_i (1 - s_i)`. -/
def totalS {I : Type*} [Fintype I] (w b : I → ℝ) : ℝ := totalW w - totalR w b

/-- Critical scale `T = √(∑_i w_i² b_i²)`. -/
def totalT {I : Type*} [Fintype I] (w b : I → ℝ) : ℝ :=
  Real.sqrt (∑ i : I, (w i) ^ 2 * (b i) ^ 2)

/-- Normalized weight `h_i = w_i / T`. -/
def normWeight {I : Type*} [Fintype I] (w b : I → ℝ) (i : I) : ℝ :=
  w i / totalT w b

/-- Standard Gaussian cumulative distribution function `Φ(z)`. -/
def stdGaussianCDF (z : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * ∫ t in Set.Iic z, Real.exp (-t ^ 2 / 2)

/-! #### Basic properties of `unifAvg` and `walsh` -/

lemma card_cube_pos (I : Type) [Fintype I] : (0 : ℝ) < Fintype.card (Cube I) := by
  exact Nat.cast_pos.mpr Fintype.card_pos

lemma unifAvg_const {I : Type} [Fintype I] {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (c : E) : unifAvg (I := I) (fun _ => c) = c := by
  unfold unifAvg
  rw [sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (card_cube_pos I).ne', one_smul]

lemma unifAvg_add {I : Type} [Fintype I] {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f g : Cube I → E) : unifAvg (fun x => f x + g x) = unifAvg f + unifAvg g := by
  unfold unifAvg; rw [sum_add_distrib, smul_add]

lemma unifAvg_sub {I : Type} [Fintype I] {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : Cube I → E) : unifAvg (fun x => f x - g x) = unifAvg f - unifAvg g := by
  unfold unifAvg; rw [sum_sub_distrib, smul_sub]

lemma unifAvg_smul {I : Type} [Fintype I] {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (c : ℝ) (f : Cube I → E) : unifAvg (fun x => c • f x) = c • unifAvg f := by
  unfold unifAvg; rw [← smul_sum, smul_comm]

lemma unifAvg_mul_left {I : Type} [Fintype I] (c : ℝ) (f : Cube I → ℝ) :
    unifAvg (fun x => c * f x) = c * unifAvg f :=
  unifAvg_smul c f

lemma unifAvg_sum {I : Type} {J : Type*} [Fintype I] {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (s : Finset J) (f : J → Cube I → E) :
    unifAvg (fun x => ∑ j ∈ s, f j x) = ∑ j ∈ s, unifAvg (f j) := by
  unfold unifAvg; rw [sum_comm, smul_sum]

lemma unifAvg_nonneg {I : Type} [Fintype I] {f : Cube I → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ unifAvg f := by
  unfold unifAvg
  exact smul_nonneg (inv_nonneg.mpr (card_cube_pos I).le) (sum_nonneg fun x _ => hf x)

lemma unifAvg_mono {I : Type} [Fintype I] {f g : Cube I → ℝ} (h : ∀ x, f x ≤ g x) :
    unifAvg f ≤ unifAvg g := by
  unfold unifAvg
  exact smul_le_smul_of_nonneg_left (sum_le_sum fun x _ => h x)
    (inv_nonneg.mpr (card_cube_pos I).le)

lemma norm_unifAvg_le {I : Type} [Fintype I] {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (f : Cube I → E) :
    ‖unifAvg f‖ ≤ unifAvg (fun x => ‖f x‖) := by
  unfold unifAvg
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (card_cube_pos I))]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (card_cube_pos I).le)

lemma unifAvg_prod_factor {I : Type} [Fintype I] {R : Type*} [CommRing R] [Algebra ℝ R]
    (g : I → Bool → R) :
    unifAvg (fun x : Cube I => ∏ i : I, g i (x i)) =
      ∏ i : I, ((2 : ℝ)⁻¹ • (g i true + g i false)) := by
  unfold unifAvg
  have hcard : (Fintype.card (Cube I) : ℝ) = (2 : ℝ) ^ Fintype.card I := by
    simp [Cube]
  rw [hcard, ← inv_pow, ← card_univ, ← prod_const (s := (Finset.univ : Finset I))]
  have hsum : ∑ x : Cube I, ∏ i : I, g i (x i) = ∏ i : I, (g i true + g i false) := by
    have h1 := (Fintype.prod_sum (fun i (b : Bool) => g i b)).symm
    simpa [Fintype.sum_bool] using h1
  rw [hsum]
  have : ∀ (s : Finset I) (a : I → ℝ) (v : I → R),
      (∏ i ∈ s, a i) • (∏ i ∈ s, v i) = ∏ i ∈ s, (a i • v i) := by
    intro s a v
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [prod_insert hi, prod_insert hi, prod_insert hi, ← ih, Algebra.smul_def,
        Algebra.smul_def, Algebra.smul_def, map_mul]
      ring
  exact this Finset.univ (fun _ => (2 : ℝ)⁻¹) (fun i => g i true + g i false)

lemma unifAvg_prod_factor_real {I : Type} [Fintype I] (g : I → Bool → ℝ) :
    unifAvg (fun x : Cube I => ∏ i : I, g i (x i)) =
      ∏ i : I, ((g i true + g i false) / 2) := by
  simpa [smul_eq_mul, div_eq_inv_mul] using unifAvg_prod_factor (R := ℝ) g

lemma walsh_mul {I : Type} (J K : Finset I) (x : Cube I) :
    walsh J x * walsh K x = walsh (symmDiff J K) x := by
  classical
  unfold walsh
  have hJ : ∏ i ∈ J, bit i x = ∏ i ∈ J ∪ K, (if i ∈ J then bit i x else 1) := by
    rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.union_inter_cancel_left]
  have hK : ∏ i ∈ K, bit i x = ∏ i ∈ J ∪ K, (if i ∈ K then bit i x else 1) := by
    rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.union_inter_cancel_right]
  have hS : ∏ i ∈ symmDiff J K, bit i x =
      ∏ i ∈ J ∪ K, (if i ∈ symmDiff J K then bit i x else 1) := by
    rw [← Finset.prod_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr Finset.symmDiff_subset_union]
  rw [hJ, hK, hS, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hiJ : i ∈ J <;> by_cases hiK : i ∈ K <;>
    simp [hiJ, hiK, Finset.mem_symmDiff, bit, ← sq, sgn_sq]

lemma walsh_sq {I : Type} (J : Finset I) (x : Cube I) : (walsh J x) ^ 2 = 1 := by
  rw [sq, walsh_mul, symmDiff_self]; simp [walsh]

lemma abs_walsh {I : Type} (J : Finset I) (x : Cube I) : |walsh J x| = 1 := by
  unfold walsh
  rw [Finset.abs_prod]
  exact Finset.prod_eq_one fun i _ => abs_sgn (x i)

lemma unifAvg_walsh {I : Type} [Fintype I] (J : Finset I) :
    unifAvg (walsh J) = if J = ∅ then 1 else 0 := by
  have h : walsh J = fun x => ∏ i : I, (if i ∈ J then sgn (x i) else 1) := by
    ext x; unfold walsh bit
    rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [h, unifAvg_prod_factor_real (fun i b => if i ∈ J then sgn b else 1)]
  by_cases hJ : J = ∅
  · subst hJ; simp
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hJ
    rw [ite_eq_right hJ]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [hi, sgn]

lemma walsh_orthog {I : Type} [Fintype I] (J K : Finset I) :
    unifAvg (fun x => walsh J x * walsh K x) = if J = K then 1 else 0 := by
  simp_rw [walsh_mul, unifAvg_walsh]
  by_cases h : J = K
  · subst h; simp
  · have hne : symmDiff J K ≠ ∅ := by
      intro heq; exact h (symmDiff_eq_bot.mp heq)
    simp [h, hne]

lemma walsh_expansion {I : Type} [Fintype I] (f : Cube I → ℝ) (x : Cube I) :
    f x = ∑ J : Finset I, walshCoeff f J * walsh J x := by
  have hsum : ∑ J : Finset I, walshCoeff f J * walsh J x =
      unifAvg (fun y => f y * ∑ J : Finset I, walsh J y * walsh J x) := by
    simp_rw [mul_sum, unifAvg_sum, walshCoeff]
    refine Finset.sum_congr rfl fun J _ => ?_
    unfold unifAvg; simp [smul_eq_mul, Finset.sum_mul, mul_assoc]
  rw [hsum]
  have hdelta : ∀ y : Cube I,
      ∑ J : Finset I, walsh J y * walsh J x = if y = x then (Fintype.card (Cube I) : ℝ) else 0 := by
    intro y
    have h1 : ∑ J : Finset I, walsh J y * walsh J x =
        ∏ i : I, (1 + bit i y * bit i x) := by
      rw [Fintype.prod_add]
      let eCompl : Finset I ≃ Finset I := ⟨compl, compl, compl_compl, compl_compl⟩
      have hbi : ∑ J : Finset I, ∏ i ∈ J, bit i y * bit i x =
          ∑ J : Finset I, ∏ i ∈ Jᶜ, bit i y * bit i x :=
        Fintype.sum_equiv eCompl _ _ fun J => by simp [eCompl]
      simp_rw [walsh, ← Finset.prod_mul_distrib]
      simpa using hbi
    rw [h1]
    by_cases hyx : y = x
    · subst hyx
      have : ∀ i : I, 1 + bit i y * bit i y = 2 := fun i => by
        rw [← sq, bit, sgn_sq]; norm_num
      simp [this, Cube]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hyx
      rw [ite_eq_right hyx]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      cases hyi : y i <;> cases hxi : x i <;> simp_all [bit, sgn]
  simp_rw [hdelta]
  unfold unifAvg
  simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte, smul_eq_mul]
  rw [mul_comm (f x), ← mul_assoc, inv_mul_cancel₀ (card_cube_pos I).ne', one_mul]

lemma walsh_parseval {I : Type} [Fintype I] (f g : Cube I → ℝ) :
    unifAvg (fun x => f x * g x) = ∑ J : Finset I, walshCoeff f J * walshCoeff g J := by
  conv_lhs =>
    arg 1; ext x
    rw [walsh_expansion f x]
  simp_rw [sum_mul, unifAvg_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  have : (fun x => walshCoeff f J * walsh J x * g x) =
      fun x => walshCoeff f J * (g x * walsh J x) := by ext x; ring
  rw [this, unifAvg_mul_left]; rfl

lemma unifAvg_prodDensity {I : Type} [Fintype I] (b : I → ℝ) :
    unifAvg (prodDensity b) = 1 := by
  have h : prodDensity b = fun x => ∏ i : I, (1 + b i * sgn (x i)) := rfl
  rw [h, unifAvg_prod_factor_real (fun i c => 1 + b i * sgn c)]
  refine Finset.prod_eq_one fun i _ => ?_
  simp [sgn]; ring

lemma prodDensity_nonneg {I : Type} [Fintype I] {b : I → ℝ} (hb : ∀ i, |b i| ≤ 1)
    (x : Cube I) : 0 ≤ prodDensity b x := by
  refine Finset.prod_nonneg fun i _ => ?_
  have h1 : |b i * bit i x| ≤ 1 := by rw [abs_mul, bit, abs_sgn, mul_one]; exact hb i
  linarith [neg_abs_le (b i * bit i x)]

lemma hasWeightedDeg_const {I : Type} [Fintype I] {w : I → ℝ} {d : ℝ} (hd : 0 ≤ d) (c : ℝ) :
    HasWeightedDeg w d (fun _ => c) := by
  intro J hJ
  have hne : J ≠ ∅ := by intro h; subst h; simp at hJ; linarith
  simp [walshCoeff, unifAvg_mul_left, unifAvg_walsh, hne]

lemma hasWeightedDeg_mul {I : Type} [Fintype I] {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    {d₁ d₂ : ℝ} {f₁ f₂ : Cube I → ℝ}
    (h₁ : HasWeightedDeg w d₁ f₁) (h₂ : HasWeightedDeg w d₂ f₂) :
    HasWeightedDeg w (d₁ + d₂) (fun x => f₁ x * f₂ x) := by
  intro J hJ
  unfold walshCoeff
  have hexp : ∀ x, f₁ x * f₂ x * walsh J x =
      ∑ K₁ : Finset I, ∑ K₂ : Finset I,
        (walshCoeff f₁ K₁ * walshCoeff f₂ K₂) * (walsh (symmDiff K₁ K₂) x * walsh J x) := by
    intro x
    conv_lhs => rw [walsh_expansion f₁ x, walsh_expansion f₂ x]
    simp_rw [sum_mul, mul_sum]
    refine Finset.sum_congr rfl fun K₁ _ => ?_
    rw [sum_mul]
    refine Finset.sum_congr rfl fun K₂ _ => ?_
    rw [← walsh_mul]; ring
  simp_rw [hexp, unifAvg_sum, unifAvg_mul_left, walsh_orthog]
  refine Finset.sum_eq_zero fun K₁ _ => Finset.sum_eq_zero fun K₂ _ => ?_
  by_cases heq : symmDiff K₁ K₂ = J
  · rw [ite_eq_left heq, mul_one]
    have hle : ∑ i ∈ J, w i ≤ (∑ i ∈ K₁, w i) + ∑ i ∈ K₂, w i := by
      rw [← heq]
      calc ∑ i ∈ symmDiff K₁ K₂, w i ≤ ∑ i ∈ K₁ ∪ K₂, w i :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.symmDiff_subset_union (fun i _ _ => hw i)
        _ ≤ (∑ i ∈ K₁, w i) + ∑ i ∈ K₂, w i := by
            have := Finset.sum_union_inter (s₁ := K₁) (s₂ := K₂) (f := w)
            have hi : 0 ≤ ∑ i ∈ K₁ ∩ K₂, w i := Finset.sum_nonneg fun i _ => hw i
            linarith
    by_cases h1 : d₁ < ∑ i ∈ K₁, w i
    · rw [h₁ K₁ h1, zero_mul]
    · have h2 : d₂ < ∑ i ∈ K₂, w i := by linarith
      rw [h₂ K₂ h2, mul_zero]
  · rw [ite_eq_right heq, mul_zero]

lemma approxError_bddBelow {I : Type} [Fintype I] (conv : Convention) (w b : I → ℝ) (d : ℝ) :
    BddBelow { e : ℝ | ∃ f : Cube I → ℝ, Feasible conv w d f ∧
      e = unifAvg (fun x => |f x - prodDensity b x|) } := by
  refine ⟨0, ?_⟩
  rintro e ⟨f, _, rfl⟩
  exact unifAvg_nonneg fun x => abs_nonneg _

lemma approxError_le_of_feasible {I : Type} [Fintype I] {conv : Convention} {w b : I → ℝ}
    {d : ℝ} {f : Cube I → ℝ} (hf : Feasible conv w d f) :
    approxError conv w b d ≤ unifAvg (fun x => |f x - prodDensity b x|) :=
  csInf_le (approxError_bddBelow conv w b d) ⟨f, hf, rfl⟩

lemma approxError_nonneg {I : Type} [Fintype I] {conv : Convention} {w b : I → ℝ} {d : ℝ} :
    0 ≤ approxError conv w b d := by
  by_cases hne : { e : ℝ | ∃ f : Cube I → ℝ, Feasible conv w d f ∧
      e = unifAvg (fun x => |f x - prodDensity b x|) }.Nonempty
  · exact le_csInf hne fun e ⟨f, _, he⟩ => he ▸ unifAvg_nonneg fun x => abs_nonneg _
  · unfold approxError; rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

lemma feasible_unconstrained_of {I : Type} [Fintype I] {conv : Convention} {w : I → ℝ}
    {d : ℝ} {f : Cube I → ℝ} (hf : Feasible conv w d f) :
    Feasible .unconstrained w d f := ⟨hf.1, trivial⟩

lemma feasible_of_prob {I : Type} [Fintype I] {conv : Convention} {w : I → ℝ}
    {d : ℝ} {f : Cube I → ℝ} (hf : Feasible .prob w d f) :
    Feasible conv w d f := by
  cases conv with
  | unconstrained => exact ⟨hf.1, trivial⟩
  | nonneg => exact ⟨hf.1, hf.2.1⟩
  | massOne => exact ⟨hf.1, hf.2.2⟩
  | prob => exact hf

lemma approxError_unconstrained_le {I : Type} [Fintype I] {conv : Convention} {w b : I → ℝ}
    {d : ℝ} (hd : 0 ≤ d) :
    approxError .unconstrained w b d ≤ approxError conv w b d := by
  have hne : { e : ℝ | ∃ f : Cube I → ℝ, Feasible conv w d f ∧
      e = unifAvg (fun x => |f x - prodDensity b x|) }.Nonempty := by
    refine ⟨_, fun _ => 1, ?_, rfl⟩
    refine feasible_of_prob ⟨hasWeightedDeg_const hd 1, fun _ => zero_le_one, unifAvg_const 1⟩
  exact csInf_le_csInf (approxError_bddBelow .unconstrained w b d) hne
    fun e ⟨f, hf, he⟩ => ⟨f, feasible_unconstrained_of hf, he⟩

lemma approxError_le_prob {I : Type} [Fintype I] {conv : Convention} {w b : I → ℝ}
    {d : ℝ} (hd : 0 ≤ d) :
    approxError conv w b d ≤ approxError .prob w b d := by
  have hne : { e : ℝ | ∃ f : Cube I → ℝ, Feasible .prob w d f ∧
      e = unifAvg (fun x => |f x - prodDensity b x|) }.Nonempty :=
    ⟨_, fun _ => 1, ⟨hasWeightedDeg_const hd 1, fun _ => zero_le_one, unifAvg_const 1⟩, rfl⟩
  exact csInf_le_csInf (approxError_bddBelow conv w b d) hne
    fun e ⟨f, hf, he⟩ => ⟨f, feasible_of_prob hf, he⟩

lemma approxError_mono_deg {I : Type} [Fintype I] {conv : Convention} {w b : I → ℝ}
    {d₁ d₂ : ℝ} (hd₁ : 0 ≤ d₁) (hle : d₁ ≤ d₂) :
    approxError conv w b d₂ ≤ approxError conv w b d₁ := by
  have hne : { e : ℝ | ∃ f : Cube I → ℝ, Feasible conv w d₁ f ∧
      e = unifAvg (fun x => |f x - prodDensity b x|) }.Nonempty :=
    ⟨_, fun _ => 1, feasible_of_prob
      ⟨hasWeightedDeg_const hd₁ 1, fun _ => zero_le_one, unifAvg_const 1⟩, rfl⟩
  exact csInf_le_csInf (approxError_bddBelow conv w b d₂) hne fun e ⟨f, hf, he⟩ =>
    ⟨f, ⟨fun J hJ => hf.1 J (lt_of_le_of_lt hle hJ), hf.2⟩, he⟩

/-- Duality lower bound: any bounded test orthogonal to all characters of cost `≤ d` lower-bounds
`approxError .unconstrained w b d`. -/
lemma approxError_ge_of_test {I : Type} [Fintype I] {w b : I → ℝ} {d : ℝ} (hd : 0 ≤ d)
    {ψ : Cube I → ℝ} (hψ : ∀ x, |ψ x| ≤ 1)
    (horth : ∀ J : Finset I, ∑ i ∈ J, w i ≤ d → walshCoeff ψ J = 0) :
    unifAvg (fun x => prodDensity b x * ψ x) ≤ approxError .unconstrained w b d := by
  have hne : { e : ℝ | ∃ f : Cube I → ℝ, Feasible .unconstrained w d f ∧
      e = unifAvg (fun x => |f x - prodDensity b x|) }.Nonempty :=
    ⟨_, fun _ => 1, ⟨hasWeightedDeg_const hd 1, trivial⟩, rfl⟩
  refine le_csInf hne ?_
  rintro e ⟨f, hf, rfl⟩
  have hzero : unifAvg (fun x => f x * ψ x) = 0 := by
    rw [walsh_parseval]
    refine Finset.sum_eq_zero fun J _ => ?_
    by_cases hJ : d < ∑ i ∈ J, w i
    · rw [hf.1 J hJ, zero_mul]
    · rw [horth J (le_of_not_gt hJ), mul_zero]
  have hdiff : unifAvg (fun x => prodDensity b x * ψ x) =
      unifAvg (fun x => (prodDensity b x - f x) * ψ x) := by
    have : (fun x => (prodDensity b x - f x) * ψ x) =
        fun x => prodDensity b x * ψ x - f x * ψ x := by ext x; ring
    rw [this, unifAvg_sub, hzero, sub_zero]
  rw [hdiff]
  refine unifAvg_mono fun x => ?_
  calc (prodDensity b x - f x) * ψ x ≤ |(prodDensity b x - f x) * ψ x| := le_abs_self _
    _ = |f x - prodDensity b x| * |ψ x| := by rw [abs_mul, abs_sub_comm]
    _ ≤ |f x - prodDensity b x| * 1 := mul_le_mul_of_nonneg_left (hψ x) (abs_nonneg _)
    _ = |f x - prodDensity b x| := mul_one _

/-- Parity-times-test duality: if `d + D < W`, any bounded degree-`D` function gives a lower bound. -/
lemma approxError_ge_of_parity_test {I : Type} [Fintype I] {w b : I → ℝ} {d D : ℝ}
    (hd : 0 ≤ d) (hsum : d + D < totalW w)
    {g : Cube I → ℝ} (hg : ∀ x, |g x| ≤ 1) (hdeg : HasWeightedDeg w D g) :
    unifAvg (fun x => prodDensity b x * walsh Finset.univ x * g x) ≤
      approxError .unconstrained w b d := by
  have hmul : (fun x => prodDensity b x * walsh Finset.univ x * g x) =
      fun x => prodDensity b x * (walsh Finset.univ x * g x) := by ext x; ring
  rw [hmul]
  refine approxError_ge_of_test hd (fun x => ?_) (fun J hJ => ?_)
  · rw [abs_mul, abs_walsh, one_mul]; exact hg x
  · unfold walshCoeff
    have : (fun x => walsh Finset.univ x * g x * walsh J x) =
        fun x => g x * walsh (symmDiff Finset.univ J) x := by
      ext x; rw [← walsh_mul]; ring
    rw [this]
    have hcomp : symmDiff (Finset.univ : Finset I) J = Jᶜ := by
      ext i; simp [Finset.mem_symmDiff]
    rw [hcomp]
    apply hdeg
    have htot : ∑ i ∈ Jᶜ, w i + ∑ i ∈ J, w i = totalW w := by
      rw [Finset.sum_compl_add_sum]; rfl
    linarith

/-- Scale invariance of `approxError`. -/
lemma approxError_scale {I : Type} [Fintype I] (conv : Convention) {w b : I → ℝ} {d c : ℝ}
    (hc : 0 < c) :
    approxError conv (fun i => c * w i) b (c * d) = approxError conv w b d := by
  have hdeg : ∀ f, HasWeightedDeg (fun i => c * w i) (c * d) f ↔ HasWeightedDeg w d f := by
    intro f; constructor <;> intro h J hJ <;> apply h J
    · rw [← Finset.mul_sum]; exact mul_lt_mul_of_pos_left hJ hc
    · rw [← Finset.mul_sum] at hJ; exact (mul_lt_mul_iff_right₀ hc).mp hJ
  unfold approxError Feasible
  simp_rw [hdeg]

/-- Reflection invariance: replacing `b` by `|b|` preserves `approxError`. -/
lemma approxError_abs_bias {I : Type} [Fintype I] (conv : Convention) (w b : I → ℝ) (d : ℝ) :
    approxError conv w (fun i => |b i|) d = approxError conv w b d := by
  let flip : Cube I → Cube I := fun x i => if b i < 0 then !(x i) else x i
  have hflip_inv : Function.Involutive flip := by
    intro x; ext i; simp only [flip]; split_ifs <;> simp
  let e : Cube I ≃ Cube I := hflip_inv.toPerm
  have hbit : ∀ i x, bit i (flip x) = (if b i < 0 then -1 else 1) * bit i x := by
    intro i x; simp only [flip, bit]; split_ifs <;> cases x i <;> simp [sgn]
  have hwalsh : ∀ J x, walsh J (flip x) = (∏ i ∈ J, if b i < 0 then -1 else 1) * walsh J x := by
    intro J x; unfold walsh; simp_rw [hbit, Finset.prod_mul_distrib]
  have havg : ∀ f : Cube I → ℝ, unifAvg (fun x => f (flip x)) = unifAvg f := by
    intro f; unfold unifAvg
    congr 1; exact Fintype.sum_equiv e _ _ fun _ => rfl
  have hpd : ∀ x, prodDensity (fun i => |b i|) (flip x) = prodDensity b x := by
    intro x; unfold prodDensity
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hbit]
    by_cases h : b i < 0
    · simp [h, abs_of_neg h]
    · simp [h, abs_of_nonneg (le_of_not_gt h)]
  have hcoeff : ∀ f J, walshCoeff (fun x => f (flip x)) J =
      (∏ i ∈ J, if b i < 0 then -1 else 1) * walshCoeff f J := by
    intro f J; unfold walshCoeff
    rw [← havg (fun x => f (flip x) * walsh J x)]
    have : (fun x => f (flip (flip x)) * walsh J (flip x)) =
        fun x => (∏ i ∈ J, if b i < 0 then -1 else 1) * (f x * walsh J x) := by
      ext x; rw [hflip_inv x, hwalsh]; ring
    rw [this, unifAvg_mul_left]
  have hfeas : ∀ f, Feasible conv w d (fun x => f (flip x)) ↔ Feasible conv w d f := by
    intro f
    have hd : HasWeightedDeg w d (fun x => f (flip x)) ↔ HasWeightedDeg w d f := by
      constructor <;> intro h J hJ
      · have h0 := h J hJ; rw [hcoeff] at h0
        have hne : (∏ i ∈ J, if b i < 0 then (-1 : ℝ) else 1) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i _ => by split_ifs <;> norm_num
        exact (mul_eq_zero.mp h0).resolve_left hne
      · rw [hcoeff, h J hJ, mul_zero]
    cases conv with
    | unconstrained => exact and_congr_left' hd
    | nonneg =>
      refine and_congr hd ⟨fun h x => by simpa [hflip_inv x] using h (flip x), fun h x => h _⟩
    | massOne => exact and_congr hd (by rw [havg])
    | prob =>
      refine and_congr hd (and_congr
        ⟨fun h x => by simpa [hflip_inv x] using h (flip x), fun h x => h _⟩
        (by rw [havg]))
  unfold approxError
  congr 1; ext r; constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨fun x => f (flip x), (hfeas f).mpr hf, ?_⟩
    rw [← havg (fun x => |f x - prodDensity (fun i => |b i|) x|)]
    simp_rw [hpd]
  · rintro ⟨f, hf, rfl⟩
    refine ⟨fun x => f (flip x), (hfeas f).mpr hf, ?_⟩
    rw [← havg (fun x => |f (flip x) - prodDensity (fun i => |b i|) x|)]
    congr 1; ext x; rw [hflip_inv, hpd]

/-! #### Gaussian tail bounds -/

lemma stdGaussianCDF_neg_eq (z : ℝ) :
    stdGaussianCDF (-z) = (Real.sqrt (2 * Real.pi))⁻¹ * ∫ t in Set.Ici z, Real.exp (-t ^ 2 / 2) := by
  unfold stdGaussianCDF
  congr 1
  have h2 : ∫ t in Set.Iic (-z), Real.exp (-t ^ 2 / 2) =
      ∫ t, (Set.Iic (-z)).indicator (fun t : ℝ => Real.exp (-t ^ 2 / 2)) t :=
    (MeasureTheory.integral_indicator measurableSet_Iic).symm
  have h3 : ∫ t in Set.Ici z, Real.exp (-t ^ 2 / 2) =
      ∫ t, (Set.Ici z).indicator (fun t : ℝ => Real.exp (-t ^ 2 / 2)) t :=
    (MeasureTheory.integral_indicator measurableSet_Ici).symm
  rw [h2, h3, ← MeasureTheory.integral_neg_eq_self]
  congr 1; ext t
  by_cases ht : t ∈ Set.Ici z
  · have hnt : -t ∈ Set.Iic (-z) := by simpa using ht
    simp [ht, hnt]
  · have hnt : -t ∉ Set.Iic (-z) := by simpa using ht
    rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem hnt]

lemma integrableOn_exp_neg_sq_div_two (z : ℝ) :
    IntegrableOn (fun t : ℝ => Real.exp (-t ^ 2 / 2)) (Set.Ici z) := by
  have hint : Integrable (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2)) :=
    integrable_exp_neg_mul_sq (by positivity)
  have heq : (fun t : ℝ => Real.exp (-t ^ 2 / 2)) = fun t => Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
    ext t; ring_nf
  rw [heq]
  exact hint.integrableOn

lemma stdGaussianCDF_neg_le {z : ℝ} (hz : 0 < z) :
    stdGaussianCDF (-z) ≤ (Real.sqrt (2 * Real.pi) * z)⁻¹ * Real.exp (-z ^ 2 / 2) := by
  rw [stdGaussianCDF_neg_eq, mul_inv, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hle : ∀ t ∈ Set.Ici z, Real.exp (-t ^ 2 / 2) ≤ z⁻¹ * (t * Real.exp (-t ^ 2 / 2)) := by
    intro t ht
    rw [Set.mem_Ici] at ht
    have : 1 ≤ z⁻¹ * t := by rw [← div_eq_inv_mul, one_le_div hz]; exact ht
    calc Real.exp (-t ^ 2 / 2) = 1 * Real.exp (-t ^ 2 / 2) := (one_mul _).symm
      _ ≤ (z⁻¹ * t) * Real.exp (-t ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
      _ = z⁻¹ * (t * Real.exp (-t ^ 2 / 2)) := by ring
  have hderiv : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ => -Real.exp (-s ^ 2 / 2)) (t * Real.exp (-t ^ 2 / 2)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => -s ^ 2 / 2) (-t) t := by
      convert ((hasDerivAt_pow 2 t).neg.div_const 2) using 1; ring
    have h2 := (h1.exp).neg
    convert h2 using 1; ring
  have htend : Tendsto (fun s : ℝ => -Real.exp (-s ^ 2 / 2)) atTop (nhds 0) := by
    have h1 : Tendsto (fun s : ℝ => -s ^ 2 / 2) atTop atBot := by
      have hsq : Tendsto (fun s : ℝ => s ^ 2 / 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num)
      have hneg := tendsto_neg_atTop_atBot.comp hsq
      exact hneg.congr (fun s => by simp [neg_div])
    simpa using (Real.tendsto_exp_atBot.comp h1).neg
  have hcont : ContinuousWithinAt (fun s : ℝ => -Real.exp (-s ^ 2 / 2)) (Set.Ici z) z :=
    (Continuous.continuousAt (by fun_prop)).continuousWithinAt
  have hint2 : IntegrableOn (fun t : ℝ => t * Real.exp (-t ^ 2 / 2)) (Set.Ici z) := by
    have h := integrableOn_Ioi_deriv_of_nonneg hcont
      (fun t _ => hderiv t)
      (fun t ht => mul_nonneg (le_trans hz.le ht.le) (Real.exp_pos _).le)
      htend
    exact (integrableOn_Ici_iff_integrableOn_Ioi).mpr h
  have hval : ∫ t in Set.Ici z, t * Real.exp (-t ^ 2 / 2) = Real.exp (-z ^ 2 / 2) := by
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
    have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont
      (fun t _ => hderiv t)
      (hint2.mono_set Set.Ioi_subset_Ici_self)
      htend
    simpa using h
  calc ∫ t in Set.Ici z, Real.exp (-t ^ 2 / 2)
      ≤ ∫ t in Set.Ici z, z⁻¹ * (t * Real.exp (-t ^ 2 / 2)) :=
        setIntegral_mono_on (integrableOn_exp_neg_sq_div_two z) (hint2.const_mul _)
          measurableSet_Ici hle
    _ = z⁻¹ * ∫ t in Set.Ici z, t * Real.exp (-t ^ 2 / 2) := integral_const_mul _ _
    _ = z⁻¹ * Real.exp (-z ^ 2 / 2) := by rw [hval]

lemma stdGaussianCDF_neg_ge {z : ℝ} (hz : 0 ≤ z) :
    (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z + 1) ^ 2 / 2) ≤ stdGaussianCDF (-z) := by
  rw [stdGaussianCDF_neg_eq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsub : Set.Icc z (z + 1) ⊆ Set.Ici z := fun t ht => ht.1
  have hle : ∫ t in Set.Icc z (z + 1), Real.exp (-t ^ 2 / 2) ≤
      ∫ t in Set.Ici z, Real.exp (-t ^ 2 / 2) :=
    setIntegral_mono_set (integrableOn_exp_neg_sq_div_two z)
      (ae_of_all _ fun t => (Real.exp_pos _).le) (ae_of_all _ hsub)
  have hlow : Real.exp (-(z + 1) ^ 2 / 2) ≤ ∫ t in Set.Icc z (z + 1), Real.exp (-t ^ 2 / 2) := by
    have hconst : ∫ _ in Set.Icc z (z + 1), Real.exp (-(z + 1) ^ 2 / 2) =
        Real.exp (-(z + 1) ^ 2 / 2) := by
      simp
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (by simp))
      ((integrableOn_exp_neg_sq_div_two z).mono_set hsub) measurableSet_Icc ?_
    intro t ht
    refine Real.exp_le_exp.mpr ?_
    have : t ^ 2 ≤ (z + 1) ^ 2 := by nlinarith [ht.1, ht.2]
    linarith
  exact hlow.trans hle

/-! ### Section 2: Elementary Fourier tools (Poisson attenuation, bandlimited kernel, smoothed step) -/

/-- `∫_{0}^∞ exp(-a t) dt = a⁻¹` for `Re(a) > 0`. -/
lemma integral_cexp_neg_Ioi {a : ℂ} (ha : 0 < a.re) :
    ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(a * (t : ℂ))) = a⁻¹ := by
  have ha0 : a ≠ 0 := by intro h; simp [h] at ha
  have hderiv : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ => -a⁻¹ * Complex.exp (-(a * (s : ℂ))))
        (Complex.exp (-(a * (t : ℂ)))) t := by
    intro t
    have hc : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
    have h1 : HasDerivAt (fun s : ℝ => -(a * (s : ℂ))) (-a) t := by
      have h0 : HasDerivAt (fun s : ℝ => a * (s : ℂ)) a t := by simpa using hc.const_mul a
      exact h0.neg
    have h2 := (h1.cexp).const_mul (-a⁻¹)
    convert h2 using 1
    field_simp [ha0]
  have htend : Tendsto (fun s : ℝ => -a⁻¹ * Complex.exp (-(a * (s : ℂ)))) atTop (nhds 0) := by
    rw [← mul_zero (-a⁻¹)]
    refine Tendsto.const_mul (-a⁻¹) ?_
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : ∀ s : ℝ, ‖Complex.exp (-(a * (s : ℂ)))‖ = Real.exp (-a.re * s) := fun s => by
      rw [Complex.norm_exp]; simp
    simp_rw [hnorm]
    have hbot : Tendsto (fun s : ℝ => -a.re * s) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha) tendsto_id
    exact Real.tendsto_exp_atBot.comp hbot
  have hint_real : IntegrableOn (fun t : ℝ => Real.exp (-a.re * t)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0
  have hint : IntegrableOn (fun t : ℝ => Complex.exp (-(a * (t : ℂ)))) (Set.Ioi 0) := by
    refine hint_real.mono' ?_ (ae_of_all _ fun t => ?_)
    · exact (Continuous.aestronglyMeasurable (by fun_prop))
    · rw [Complex.norm_exp]; simp
  have hcont : ContinuousWithinAt (fun s : ℝ => -a⁻¹ * Complex.exp (-(a * (s : ℂ))))
      (Set.Ici 0) 0 :=
    (Continuous.continuousAt (by fun_prop)).continuousWithinAt
  have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont
    (fun t _ => hderiv t) hint htend
  simpa using hval

private lemma integrable_exp_neg_abs {t : ℝ} (ht : 0 < t) :
    Integrable (fun ω : ℝ => Real.exp (-t * |ω|)) := by
  have h1 : IntegrableOn (fun ω : ℝ => Real.exp (-t * ω)) (Set.Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ht) 0)
  rw [← integrableOn_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
  refine IntegrableOn.union ?_ ?_
  · have hneg : IntegrableOn (fun ω : ℝ => Real.exp (-t * (-ω))) (Set.Iic 0) := by
      have := h1.comp_neg
      simpa [Set.neg_Ici] using this
    refine hneg.congr_fun (fun ω hω => ?_) measurableSet_Iic
    dsimp only; rw [abs_of_nonpos hω]
  · refine h1.congr_fun (fun ω hω => ?_) measurableSet_Ici
    dsimp only; rw [abs_of_nonneg hω]

/-- Fourier transform of `ω ↦ exp(-t |ω|)` is `ξ ↦ 2t / (t² + (2π ξ)²)`. -/
lemma fourier_exp_neg_abs {t : ℝ} (ht : 0 < t) (ξ : ℝ) :
    𝓕 (fun ω : ℝ => (Real.exp (-t * |ω|) : ℂ)) ξ =
      ((2 * t / (t ^ 2 + (2 * Real.pi * ξ) ^ 2) : ℝ) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp_rw [smul_eq_mul]
  have hint : Integrable (fun ω : ℝ =>
      Complex.exp (↑(-2 * Real.pi * ω * ξ) * Complex.I) * (Real.exp (-t * |ω|) : ℂ)) := by
    refine (integrable_exp_neg_abs ht).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun ω => ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [← integral_add_compl measurableSet_Ioi hint]
  have hpos : ∫ ω in Set.Ioi (0 : ℝ),
      Complex.exp (↑(-2 * Real.pi * ω * ξ) * Complex.I) * (Real.exp (-t * |ω|) : ℂ) =
      ((t : ℂ) + ↑(2 * Real.pi * ξ) * Complex.I)⁻¹ := by
    have heq : Set.EqOn
        (fun ω : ℝ => Complex.exp (↑(-2 * Real.pi * ω * ξ) * Complex.I) * (Real.exp (-t * |ω|) : ℂ))
        (fun ω : ℝ => Complex.exp (-(((t : ℂ) + ↑(2 * Real.pi * ξ) * Complex.I) * (ω : ℂ))))
        (Set.Ioi 0) := by
      intro ω hω; dsimp only
      rw [abs_of_pos hω, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq]
    exact integral_cexp_neg_Ioi (by simp [ht])
  have hneg : ∫ ω in (Set.Ioi (0 : ℝ))ᶜ,
      Complex.exp (↑(-2 * Real.pi * ω * ξ) * Complex.I) * (Real.exp (-t * |ω|) : ℂ) =
      ((t : ℂ) - ↑(2 * Real.pi * ξ) * Complex.I)⁻¹ := by
    have hcompl : (Set.Ioi (0 : ℝ))ᶜ = Set.Iic 0 := Set.compl_Ioi
    rw [hcompl]
    have h1 : ∫ ω in Set.Iic (0 : ℝ),
        Complex.exp (↑(-2 * Real.pi * ω * ξ) * Complex.I) * (Real.exp (-t * |ω|) : ℂ) =
        ∫ ω in Set.Ici (0 : ℝ),
        Complex.exp (↑(2 * Real.pi * ω * ξ) * Complex.I) * (Real.exp (-t * |ω|) : ℂ) := by
      rw [← MeasureTheory.integral_indicator measurableSet_Iic,
        ← MeasureTheory.integral_indicator measurableSet_Ici,
        ← MeasureTheory.integral_neg_eq_self]
      congr 1; ext ω
      by_cases hω : ω ∈ Set.Ici (0 : ℝ)
      · have hn : -ω ∈ Set.Iic (0 : ℝ) := by simpa using hω
        rw [Set.indicator_of_mem hω, Set.indicator_of_mem hn]
        simp [abs_neg]
      · have hn : -ω ∉ Set.Iic (0 : ℝ) := by simpa using hω
        rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hn]
    rw [h1, MeasureTheory.integral_Ici_eq_integral_Ioi]
    have heq : Set.EqOn
        (fun ω : ℝ => Complex.exp (↑(2 * Real.pi * ω * ξ) * Complex.I) * (Real.exp (-t * |ω|) : ℂ))
        (fun ω : ℝ => Complex.exp (-(((t : ℂ) - ↑(2 * Real.pi * ξ) * Complex.I) * (ω : ℂ))))
        (Set.Ioi 0) := by
      intro ω hω; dsimp only
      rw [abs_of_pos hω, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq]
    exact integral_cexp_neg_Ioi (by simp [ht])
  rw [hpos, hneg]
  have hd1 : (t : ℂ) + ↑(2 * Real.pi * ξ) * Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hd2 : (t : ℂ) - ↑(2 * Real.pi * ξ) * Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hd3 : ((t ^ 2 + (2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity : (0 : ℝ) < t ^ 2 + (2 * Real.pi * ξ) ^ 2).ne'
  rw [Complex.ofReal_div]
  have hprod : ((t : ℂ) + ↑(2 * Real.pi * ξ) * Complex.I) *
      ((t : ℂ) - ↑(2 * Real.pi * ξ) * Complex.I) =
      ((t ^ 2 + (2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ) := by
    push_cast
    calc ((t : ℂ) + (2 * (Real.pi : ℂ) * (ξ : ℂ)) * Complex.I) *
          ((t : ℂ) - (2 * (Real.pi : ℂ) * (ξ : ℂ)) * Complex.I)
        = (t : ℂ) ^ 2 - (2 * (Real.pi : ℂ) * (ξ : ℂ)) ^ 2 * Complex.I ^ 2 := by ring
      _ = (t : ℂ) ^ 2 + (2 * (Real.pi : ℂ) * (ξ : ℂ)) ^ 2 := by rw [Complex.I_sq]; ring
  rw [inv_add_inv hd1 hd2, hprod]
  push_cast; ring

/-- Upper half-plane exponential attenuation via the Poisson/Cauchy kernel. -/
lemma norm_sum_cexp_neg_le {α : Type*} (F : Finset α) (d : α → ℂ) (ω : α → ℝ)
    (hω : ∀ j ∈ F, 0 ≤ ω j) {t M : ℝ} (ht : 0 < t)
    (hM : ∀ y : ℝ, ‖∑ j ∈ F, d j * Complex.exp (Complex.I * (ω j * y : ℝ))‖ ≤ M) :
    ‖∑ j ∈ F, d j * Complex.exp (-(t * ω j : ℝ))‖ ≤ M := by
  let f : ℝ → ℂ := fun u => (Real.exp (-t * |u|) : ℂ)
  have hf_cont : Continuous f := by fun_prop
  have hf_int : Integrable f := (integrable_exp_neg_abs ht).ofReal
  let K : ℝ → ℝ := fun ξ => 2 * t / (t ^ 2 + (2 * Real.pi * ξ) ^ 2)
  have hK_cont : Continuous K := by
    dsimp only [K]
    exact continuous_const.div (by fun_prop) fun ξ => (by positivity : (0 : ℝ) < _).ne'
  have hFf : 𝓕 f = fun ξ => (K ξ : ℂ) := funext fun ξ => fourier_exp_neg_abs ht ξ
  have hK_int : Integrable K := by
    have h0 : Integrable (fun u : ℝ => (1 + u ^ 2)⁻¹) := integrable_inv_one_add_sq
    have hscale : Integrable (fun ξ : ℝ => (1 + ((2 * Real.pi / t) * ξ) ^ 2)⁻¹) :=
      h0.comp_mul_left' (by positivity : (2 * Real.pi / t) ≠ 0)
    have hconst : Integrable (fun ξ : ℝ => (2 / t) * (1 + ((2 * Real.pi / t) * ξ) ^ 2)⁻¹) :=
      hscale.const_mul (2 / t)
    refine hconst.congr (ae_of_all _ fun ξ => ?_)
    dsimp only [K]
    have ht0 : t ≠ 0 := ht.ne'
    have hden : t ^ 2 + (2 * Real.pi * ξ) ^ 2 ≠ 0 := (by positivity : (0 : ℝ) < _).ne'
    field_simp [ht0, hden]
  have hFf_int : Integrable (𝓕 f) := by rw [hFf]; exact hK_int.ofReal
  have hinv : ∀ u : ℝ, 𝓕⁻ (𝓕 f) u = f u := fun u =>
    congrFun (hf_cont.fourierInv_fourier_eq hf_int hFf_int) u
  have hK_nonneg : ∀ ξ, 0 ≤ K ξ := fun ξ => by dsimp only [K]; positivity
  have hK_one : ∫ ξ : ℝ, K ξ = 1 := by
    have h0 := hinv 0
    rw [Real.fourierInv_eq', hFf] at h0
    simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      one_smul, f, abs_zero, Real.exp_zero, Complex.ofReal_one] at h0
    have hre : Complex.reCLM (∫ v : ℝ, (K v : ℂ)) = 1 := by
      simpa using congrArg Complex.reCLM h0
    have hcomm := Complex.reCLM.integral_comp_comm hK_int.ofReal
    simpa using hcomm.trans hre
  have hterm : ∀ j ∈ F,
      d j * Complex.exp (-(t * ω j : ℝ)) =
        ∫ ξ : ℝ, (K ξ : ℂ) * (d j * Complex.exp (Complex.I * (ω j * (2 * Real.pi * ξ) : ℝ))) := by
    intro j hj
    have hj_inv := hinv (ω j)
    rw [Real.fourierInv_eq', hFf] at hj_inv
    simp only [f, abs_of_nonneg (hω j hj), smul_eq_mul] at hj_inv
    have hre : Complex.exp (-(t * ω j : ℝ)) =
        ∫ ξ : ℝ, (K ξ : ℂ) * Complex.exp (Complex.I * (ω j * (2 * Real.pi * ξ) : ℝ)) := by
      have hexp : Complex.exp (-(t * ω j : ℝ)) = (Real.exp (-t * ω j) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      rw [hexp, ← hj_inv]
      congr 1; ext ξ
      rw [mul_comm (K ξ : ℂ)]
      congr 1; congr 1
      have hin : inner ℝ ξ (ω j) = ω j * ξ := rfl
      rw [hin]; push_cast; ring
    rw [hre, ← MeasureTheory.integral_const_mul]
    congr 1; ext ξ; ring
  have hint_j : ∀ j ∈ F,
      Integrable (fun ξ : ℝ =>
        (K ξ : ℂ) * (d j * Complex.exp (Complex.I * (ω j * (2 * Real.pi * ξ) : ℝ)))) := by
    intro j _
    have hcont : Continuous (fun ξ : ℝ =>
        (K ξ : ℂ) * (d j * Complex.exp (Complex.I * (ω j * (2 * Real.pi * ξ) : ℝ)))) :=
      (Complex.continuous_ofReal.comp hK_cont).mul (by fun_prop)
    refine (hK_int.const_mul ‖d j‖).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun ξ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hK_nonneg ξ),
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, mul_comm]
  have hsum_int : ∀ s : Finset α, (∀ j ∈ s, Integrable (fun ξ : ℝ =>
      (K ξ : ℂ) * (d j * Complex.exp (Complex.I * (ω j * (2 * Real.pi * ξ) : ℝ))))) →
      Integrable (fun ξ : ℝ => ∑ j ∈ s, (K ξ : ℂ) * (d j * Complex.exp (Complex.I * (ω j * (2 * Real.pi * ξ) : ℝ)))) ∧
      ∑ j ∈ s, ∫ ξ : ℝ, (K ξ : ℂ) * (d j * Complex.exp (Complex.I * (ω j * (2 * Real.pi * ξ) : ℝ))) =
      ∫ ξ : ℝ, ∑ j ∈ s, (K ξ : ℂ) * (d j * Complex.exp (Complex.I * (ω j * (2 * Real.pi * ξ) : ℝ))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hs
      obtain ⟨hint_s, heq_s⟩ := ih (fun j hj => hs j (Finset.mem_insert_of_mem hj))
      have hint_a := hs a (Finset.mem_insert_self a s)
      have hadd := hint_a.add hint_s
      have hfun : (fun ξ : ℝ => ∑ j ∈ insert a s, (K ξ : ℂ) * (d j * Complex.exp (Complex.I * (ω j * (2 * Real.pi * ξ) : ℝ)))) =
          fun ξ => (K ξ : ℂ) * (d a * Complex.exp (Complex.I * (ω a * (2 * Real.pi * ξ) : ℝ))) +
            ∑ j ∈ s, (K ξ : ℂ) * (d j * Complex.exp (Complex.I * (ω j * (2 * Real.pi * ξ) : ℝ))) := by
        ext ξ; exact Finset.sum_insert ha
      refine ⟨hfun ▸ hadd, ?_⟩
      rw [Finset.sum_insert ha, heq_s, ← integral_add hint_a hint_s, hfun]
  have hsum_eq : ∑ j ∈ F, d j * Complex.exp (-(t * ω j : ℝ)) =
      ∫ ξ : ℝ, (K ξ : ℂ) * (∑ j ∈ F, d j * Complex.exp (Complex.I * (ω j * (2 * Real.pi * ξ) : ℝ))) := by
    rw [Finset.sum_congr rfl hterm, (hsum_int F hint_j).2]
    congr 1; ext ξ; rw [Finset.mul_sum]
  rw [hsum_eq]
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
  calc ‖∫ ξ : ℝ, (K ξ : ℂ) *
        (∑ j ∈ F, d j * Complex.exp (Complex.I * (ω j * (2 * Real.pi * ξ) : ℝ)))‖
      ≤ ∫ ξ : ℝ, ‖(K ξ : ℂ) *
        (∑ j ∈ F, d j * Complex.exp (Complex.I * (ω j * (2 * Real.pi * ξ) : ℝ)))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ ξ : ℝ, K ξ * M := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
          (hK_int.mul_const M) (ae_of_all _ fun ξ => ?_)
        dsimp only
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hK_nonneg ξ)]
        exact mul_le_mul_of_nonneg_left (hM (2 * Real.pi * ξ)) (hK_nonneg ξ)
    _ = M := by rw [MeasureTheory.integral_mul_const, hK_one, one_mul]

/-- Triangle bump supported on `[-1/2, 1/2]`. -/
private def triBump (t : ℝ) : ℂ := ((max 0 (1 / 2 - |t|) : ℝ) : ℂ)

@[fun_prop]
private lemma triBump_continuous : Continuous triBump := by
  unfold triBump; fun_prop

private lemma triBump_support (t : ℝ) (ht : 1 / 2 < |t|) : triBump t = 0 := by
  unfold triBump
  have : 1 / 2 - |t| ≤ 0 := by linarith
  rw [max_eq_left this]; simp

private lemma triBump_hasCompactSupport : HasCompactSupport triBump := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := (-1 / 2 : ℝ)) (b := 1 / 2)) ?_
  intro t ht
  rw [Function.mem_support] at ht
  by_contra hnot
  rw [Set.mem_Icc] at hnot
  have habs : 1 / 2 < |t| := by
    by_cases h : -1 / 2 ≤ t
    · exact lt_of_lt_of_le (not_le.mp fun h2 => hnot ⟨h, h2⟩) (le_abs_self t)
    · have hlt : t < -1 / 2 := not_le.mp h
      rw [abs_of_neg (by linarith)]; linarith
  exact ht (triBump_support t habs)

private lemma triBump_integrable : Integrable triBump :=
  triBump_continuous.integrable_of_hasCompactSupport triBump_hasCompactSupport

private lemma continuous_fourier_real {f : ℝ → ℂ} (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf

private lemma fourier_triBump_real (ξ : ℝ) : (𝓕 triBump ξ).im = 0 := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp_rw [smul_eq_mul]
  have hint : Integrable (fun v : ℝ => Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) * triBump v) := by
    refine (triBump_integrable.norm).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun v => ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have h1 : (∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) * triBump v).im =
      ∫ v : ℝ, (Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) * triBump v).im :=
    (Complex.imCLM.integral_comp_comm hint).symm
  rw [h1]
  have hodd : ∀ v : ℝ,
      (Complex.exp (↑(-2 * Real.pi * (-v) * ξ) * Complex.I) * triBump (-v)).im =
      -((Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) * triBump v).im) := by
    intro v
    simp only [triBump, abs_neg, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_add, Complex.exp_ofReal_mul_I_im]
    have : -2 * Real.pi * -v * ξ = -(-2 * Real.pi * v * ξ) := by ring
    rw [this, Real.sin_neg]; ring
  have hneg := MeasureTheory.integral_neg_eq_self (μ := volume)
    (fun v : ℝ => (Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) * triBump v).im)
  have hneg2 : ∫ v : ℝ, (Complex.exp (↑(-2 * Real.pi * (-v) * ξ) * Complex.I) * triBump (-v)).im =
      -(∫ v : ℝ, (Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) * triBump v).im) := by
    simp_rw [hodd]; exact integral_neg _
  linarith

private lemma norm_fourier_triBump_le_inv_sq {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖𝓕 triBump ξ‖ ≤ 1 / (Real.pi ^ 2 * ξ ^ 2) := by
  have him := fourier_triBump_real ξ
  have hre_eq : ‖𝓕 triBump ξ‖ = |(𝓕 triBump ξ).re| := by
    rw [Complex.norm_def, Complex.normSq_apply, him]; simp [Real.sqrt_mul_self_eq_abs]
  rw [hre_eq, Real.fourier_real_eq_integral_exp_smul]
  simp_rw [smul_eq_mul]
  have hint : Integrable (fun v : ℝ => Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) * triBump v) := by
    refine (triBump_integrable.norm).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun v => ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hre_int : (∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) * triBump v).re =
      ∫ v : ℝ, (Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) * triBump v).re :=
    (Complex.reCLM.integral_comp_comm hint).symm
  rw [hre_int]
  have heq : (fun v : ℝ => (Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) * triBump v).re) =
      fun v => Real.cos (2 * Real.pi * ξ * v) * max 0 (1 / 2 - |v|) := by
    ext v
    simp only [triBump, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.exp_ofReal_mul_I_re]
    have : -2 * Real.pi * v * ξ = -(2 * Real.pi * ξ * v) := by ring
    rw [this, Real.cos_neg]
  rw [heq]
  have hsupp : ∀ v : ℝ, v ∉ Set.Icc (-1 / 2 : ℝ) (1 / 2) →
      Real.cos (2 * Real.pi * ξ * v) * max 0 (1 / 2 - |v|) = 0 := by
    intro v hv
    rw [Set.mem_Icc] at hv
    have habs : 1 / 2 ≤ |v| := by
      by_cases h : -1 / 2 ≤ v
      · exact le_trans (not_le.mp fun h2 => hv ⟨h, h2⟩).le (le_abs_self v)
      · have hlt : v < -1 / 2 := not_le.mp h
        rw [abs_of_neg (by linarith)]; linarith
    rw [max_eq_left (by linarith : 1 / 2 - |v| ≤ 0), mul_zero]
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  let α := 2 * Real.pi * ξ
  have hα : α ≠ 0 := by positivity
  have hsplit : ∫ v in (-1 / 2 : ℝ)..(1 / 2), Real.cos (α * v) * max 0 (1 / 2 - |v|) =
      (∫ v in (-1 / 2 : ℝ)..0, Real.cos (α * v) * max 0 (1 / 2 - |v|)) +
      (∫ v in (0 : ℝ)..(1 / 2), Real.cos (α * v) * max 0 (1 / 2 - |v|)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)).symm
  rw [hsplit]
  have heven : ∫ v in (-1 / 2 : ℝ)..0, Real.cos (α * v) * max 0 (1 / 2 - |v|) =
      ∫ v in (0 : ℝ)..(1 / 2), Real.cos (α * v) * max 0 (1 / 2 - |v|) := by
    have h := intervalIntegral.integral_comp_neg
      (f := fun v : ℝ => Real.cos (α * v) * max 0 (1 / 2 - |v|)) (a := (0 : ℝ)) (b := 1 / 2)
    have h1 : ∫ v in (0 : ℝ)..(1 / 2), Real.cos (α * -v) * max 0 (1 / 2 - |-v|) =
        ∫ v in (0 : ℝ)..(1 / 2), Real.cos (α * v) * max 0 (1 / 2 - |v|) := by
      congr 1; ext v; rw [mul_neg, Real.cos_neg, abs_neg]
    rw [h1] at h
    have hneg_eq : (-1 / 2 : ℝ) = -(1 / 2 : ℝ) := by ring
    rw [hneg_eq]
    simpa using h.symm
  rw [heven, ← two_mul]
  have hpos_eq : ∫ v in (0 : ℝ)..(1 / 2), Real.cos (α * v) * max 0 (1 / 2 - |v|) =
      ∫ v in (0 : ℝ)..(1 / 2), (1 / 2 - v) * Real.cos (α * v) := by
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hv
    rw [abs_of_nonneg hv.1, max_eq_right (by linarith [hv.2]), mul_comm]
  rw [hpos_eq]
  let G : ℝ → ℝ := fun v => (1 / 2 - v) * (Real.sin (α * v) / α) - Real.cos (α * v) / α ^ 2
  have hG : ∀ v : ℝ, HasDerivAt G ((1 / 2 - v) * Real.cos (α * v)) v := by
    intro v
    have h1 : HasDerivAt (fun t => 1 / 2 - t) (-1) v := by
      have h0 := (hasDerivAt_const v (1 / 2 : ℝ)).sub (hasDerivAt_id v)
      exact h0.congr_deriv (by norm_num)
    have h2 : HasDerivAt (fun t => Real.sin (α * t) / α) (Real.cos (α * v)) v := by
      have ha : HasDerivAt (fun t => α * t) α v := by simpa using (hasDerivAt_id v).const_mul α
      convert (ha.sin.div_const α) using 1; field_simp [hα]
    have h3 : HasDerivAt (fun t => Real.cos (α * t) / α ^ 2) (-Real.sin (α * v) / α) v := by
      have ha : HasDerivAt (fun t => α * t) α v := by simpa using (hasDerivAt_id v).const_mul α
      convert (ha.cos.div_const (α ^ 2)) using 1; field_simp [hα]
    convert (h1.mul h2).sub h3 using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hG v)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hval : 2 * (G (1 / 2) - G 0) = 2 * (1 - Real.cos (α * (1 / 2))) / α ^ 2 := by
    dsimp only [G]; simp; ring
  rw [hval, abs_div, abs_of_pos (by positivity : 0 < α ^ 2)]
  have hcos : |2 * (1 - Real.cos (α * (1 / 2)))| ≤ 4 := by
    have h1 := Real.neg_one_le_cos (α * (1 / 2))
    have h2 := Real.cos_le_one (α * (1 / 2))
    rw [abs_of_nonneg (by linarith)]; linarith
  calc |2 * (1 - Real.cos (α * (1 / 2)))| / α ^ 2 ≤ 4 / α ^ 2 :=
        div_le_div_of_nonneg_right hcos (by positivity)
    _ = 1 / (Real.pi ^ 2 * ξ ^ 2) := by dsimp only [α]; field_simp [hα]; ring

/-- Existence of a bandlimited nonnegative probability kernel with `O(1 / A²)` second moment. -/
theorem exists_bandlimited_kernel :
    ∃ C_kern : ℝ, 0 < C_kern ∧ ∀ A : ℝ, 0 < A →
      ∃ p : ℝ → ℝ,
        (∀ t, 0 ≤ p t) ∧
        Integrable p ∧
        (∫ t, p t = 1) ∧
        Integrable (fun t => t ^ 2 * p t) ∧
        (∫ t, t ^ 2 * p t ≤ C_kern / A ^ 2) ∧
        (∀ ω : ℝ, A < |ω| → ∫ t : ℝ, (p t : ℂ) * Complex.exp (Complex.I * (ω * t : ℝ)) = 0) := by
  let h : ℝ → ℂ := triBump ⋆[ContinuousLinearMap.mul ℂ ℂ] triBump
  have hh_cont : Continuous h := by
    have hdef : h = fun v => ∫ t : ℝ, triBump t * triBump (v - t) := rfl
    rw [hdef]
    refine continuous_of_dominated (bound := fun t => ‖triBump t‖) ?_ ?_ triBump_integrable.norm ?_
    · intro v
      exact (triBump_continuous.mul (triBump_continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    · intro v; exact ae_of_all _ fun t => by
        rw [norm_mul]
        have hb : ‖triBump (v - t)‖ ≤ 1 := by
          simp only [triBump, Complex.norm_real, Real.norm_of_nonneg (le_max_left _ _)]
          exact max_le (by norm_num) (by linarith [abs_nonneg (v - t)])
        exact mul_le_of_le_one_right (norm_nonneg _) hb
    · exact ae_of_all _ fun t =>
        continuous_const.mul (triBump_continuous.comp (continuous_id.sub continuous_const))
  have hh_zero : ∀ v : ℝ, 1 < |v| → h v = 0 := by
    intro v hv
    change ∫ t : ℝ, triBump t * triBump (v - t) = 0
    refine MeasureTheory.integral_eq_zero_of_ae (ae_of_all _ fun t => ?_)
    by_cases ht : 1 / 2 < |t|
    · simp [triBump_support t ht]
    · have ht' : |t| ≤ 1 / 2 := not_lt.mp ht
      have hvt : 1 / 2 < |v - t| := by
        have := abs_sub_abs_le_abs_sub v t
        linarith
      simp [triBump_support (v - t) hvt]
  have hh_supp : HasCompactSupport h := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) ?_
    intro v hv
    rw [Function.mem_support] at hv
    by_contra hnot
    rw [Set.mem_Icc] at hnot
    have habs : 1 < |v| := by
      by_cases h1 : -1 ≤ v
      · exact lt_of_lt_of_le (not_le.mp fun h2 => hnot ⟨h1, h2⟩) (le_abs_self v)
      · have hlt : v < -1 := not_le.mp h1
        rw [abs_of_neg (by linarith)]; linarith
    exact hv (hh_zero v habs)
  have hh_int : Integrable h := hh_cont.integrable_of_hasCompactSupport hh_supp
  have hFh : ∀ ξ : ℝ, 𝓕 h ξ = ((𝓕 triBump ξ).re ^ 2 : ℂ) := fun ξ => by
    have h1 := Real.fourier_mul_convolution_eq triBump_integrable triBump_integrable ξ
    change 𝓕 h ξ = 𝓕 triBump ξ * 𝓕 triBump ξ at h1
    rw [h1]
    have him := fourier_triBump_real ξ
    have hre : 𝓕 triBump ξ = ((𝓕 triBump ξ).re : ℂ) := Complex.ext rfl (by simp [him])
    conv_lhs => rw [hre]
    rw [sq]
  have hFh_le_one : ∀ ξ : ℝ, (𝓕 triBump ξ).re ^ 2 ≤ 1 := by
    intro ξ
    have h1 : |(𝓕 triBump ξ).re| ≤ 1 := by
      calc |(𝓕 triBump ξ).re| ≤ ‖𝓕 triBump ξ‖ := Complex.abs_re_le_norm _
        _ ≤ ∫ v : ℝ, ‖triBump v‖ := Real.norm_fourier_le_integral_norm _ _
        _ ≤ ∫ _ in Set.Icc (-1 / 2 : ℝ) (1 / 2), (1 / 2 : ℝ) := by
            have h0 : ∀ v : ℝ, v ∉ Set.Icc (-1 / 2 : ℝ) (1 / 2) → ‖triBump v‖ = 0 := by
              intro v hv; rw [Set.mem_Icc] at hv
              have habs : 1 / 2 < |v| := by
                by_cases h' : -1 / 2 ≤ v
                · exact lt_of_lt_of_le (not_le.mp fun h2 => hv ⟨h', h2⟩) (le_abs_self v)
                · have hlt : v < -1 / 2 := not_le.mp h'
                  rw [abs_of_neg (by linarith)]; linarith
              simp [triBump_support v habs]
            rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero h0]
            refine setIntegral_mono_on (triBump_integrable.norm.integrableOn)
              (integrableOn_const (by simp)) measurableSet_Icc fun v _ => ?_
            simp only [triBump, Complex.norm_real, Real.norm_of_nonneg (le_max_left _ _)]
            exact max_le (by norm_num) (by linarith [abs_nonneg v])
        _ = 1 / 2 := by
            rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def,
              Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]; norm_num
        _ ≤ 1 := by norm_num
    have := pow_le_pow_left₀ (abs_nonneg _) h1 2
    simpa [sq_abs] using this
  have hFh_decay : ∀ ξ : ℝ, ξ ≠ 0 → (𝓕 triBump ξ).re ^ 2 ≤ 1 / (Real.pi ^ 4 * ξ ^ 4) := by
    intro ξ hξ
    have h2 := norm_fourier_triBump_le_inv_sq hξ
    have h3 : |(𝓕 triBump ξ).re| ≤ 1 / (Real.pi ^ 2 * ξ ^ 2) :=
      le_trans (Complex.abs_re_le_norm _) h2
    have hsq : (𝓕 triBump ξ).re ^ 2 ≤ (1 / (Real.pi ^ 2 * ξ ^ 2)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h3 2
    have heq : (1 / (Real.pi ^ 2 * ξ ^ 2)) ^ 2 = 1 / (Real.pi ^ 4 * ξ ^ 4) := by ring
    exact hsq.trans_eq heq
  have hFtri_cont : Continuous (fun ξ : ℝ => (𝓕 triBump ξ).re ^ 2) :=
    (Complex.continuous_re.comp (continuous_fourier_real triBump_integrable)).pow 2
  have hFh_real_int : Integrable (fun ξ : ℝ => (𝓕 triBump ξ).re ^ 2) := by
    have hdom : Integrable (fun ξ : ℝ => (2 : ℝ) * (1 + ξ ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.const_mul 2
    refine hdom.mono' hFtri_cont.aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hξ : |ξ| ≤ 1
    · have hsq : ξ ^ 2 ≤ 1 := by nlinarith [sq_abs ξ, abs_nonneg ξ]
      have : (1 : ℝ) ≤ 2 * (1 + ξ ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, one_le_div (by positivity)]; linarith
      exact le_trans (hFh_le_one ξ) this
    · have hgt : 1 < |ξ| := not_le.mp hξ
      have h1 : (1 : ℝ) < ξ ^ 2 := by nlinarith [sq_abs ξ, abs_nonneg ξ]
      have hξ0 : ξ ≠ 0 := by intro h0; subst h0; linarith
      have hpi : (1 : ℝ) ≤ Real.pi ^ 4 := one_le_pow₀ (by linarith [Real.two_le_pi])
      have h4 : 1 + ξ ^ 2 ≤ 2 * (Real.pi ^ 4 * ξ ^ 4) := by
        have hsq4 : ξ ^ 2 ≤ ξ ^ 4 := by nlinarith
        nlinarith
      have hξ4 : 0 < Real.pi ^ 4 * ξ ^ 4 := by positivity
      calc (𝓕 triBump ξ).re ^ 2 ≤ 1 / (Real.pi ^ 4 * ξ ^ 4) := hFh_decay ξ hξ0
        _ ≤ 2 * (1 + ξ ^ 2)⁻¹ := by
            rw [← div_eq_mul_inv, div_le_div_iff₀ hξ4 (by positivity)]
            linarith
  have hFh_sq_int : Integrable (fun ξ : ℝ => (2 * Real.pi * ξ) ^ 2 * (𝓕 triBump ξ).re ^ 2) := by
    have hdom : Integrable (fun ξ : ℝ => (8 * Real.pi ^ 2) * (1 + ξ ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.const_mul (8 * Real.pi ^ 2)
    refine hdom.mono' (((continuous_const.mul continuous_id).pow 2).mul hFtri_cont).aestronglyMeasurable
      (ae_of_all _ fun ξ => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    by_cases hξ : |ξ| ≤ 1
    · have hsq : ξ ^ 2 ≤ 1 := by nlinarith [sq_abs ξ, abs_nonneg ξ]
      calc (2 * Real.pi * ξ) ^ 2 * (𝓕 triBump ξ).re ^ 2
          ≤ (2 * Real.pi * ξ) ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left (hFh_le_one ξ) (by positivity)
        _ = 4 * Real.pi ^ 2 * ξ ^ 2 := by ring
        _ ≤ 4 * Real.pi ^ 2 := by nlinarith [sq_nonneg Real.pi]
        _ ≤ (8 * Real.pi ^ 2) * (1 + ξ ^ 2)⁻¹ := by
            rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg Real.pi]
    · have hgt : 1 < |ξ| := not_le.mp hξ
      have h1 : (1 : ℝ) < ξ ^ 2 := by nlinarith [sq_abs ξ, abs_nonneg ξ]
      have hξ0 : ξ ≠ 0 := by intro h0; subst h0; linarith
      have hpi0 : Real.pi ≠ 0 := Real.pi_pos.ne'
      calc (2 * Real.pi * ξ) ^ 2 * (𝓕 triBump ξ).re ^ 2
          ≤ (2 * Real.pi * ξ) ^ 2 * (1 / (Real.pi ^ 4 * ξ ^ 4)) :=
            mul_le_mul_of_nonneg_left (hFh_decay ξ hξ0) (by positivity)
        _ = 4 / (Real.pi ^ 2 * ξ ^ 2) := by field_simp [hξ0, hpi0]; ring
        _ ≤ (8 * Real.pi ^ 2) * (1 + ξ ^ 2)⁻¹ := by
            rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
            have hpi2 : (1 : ℝ) ≤ Real.pi ^ 2 := one_le_pow₀ (by linarith [Real.two_le_pi])
            have hpi4 : (1 : ℝ) ≤ Real.pi ^ 4 := one_le_pow₀ (by linarith [Real.two_le_pi])
            nlinarith
  have hFh_int : Integrable (𝓕 h) := by
    have : 𝓕 h = fun ξ => (((𝓕 triBump ξ).re ^ 2 : ℝ) : ℂ) := by
      ext ξ; rw [hFh ξ]; push_cast; rfl
    rw [this]; exact hFh_real_int.ofReal
  have hinv : ∀ v : ℝ, 𝓕⁻ (𝓕 h) v = h v := fun v =>
    congrFun (hh_cont.fourierInv_fourier_eq hh_int hFh_int) v
  have hh0_pos : 0 < (h 0).re := by
    have heq : h 0 = ∫ t : ℝ, triBump t * triBump (-t) := by
      change ∫ t : ℝ, triBump t * triBump (0 - t) = _; simp
    rw [heq]
    have hint0 : Integrable (fun t : ℝ => triBump t * triBump (-t)) := by
      refine (triBump_integrable.norm).mono' (Continuous.aestronglyMeasurable (by fun_prop))
        (ae_of_all _ fun t => ?_)
      rw [norm_mul]
      have hb : ‖triBump (-t)‖ ≤ 1 := by
        simp only [triBump, Complex.norm_real, abs_neg, Real.norm_of_nonneg (le_max_left _ _)]
        exact max_le (by norm_num) (by linarith [abs_nonneg t])
      exact mul_le_of_le_one_right (norm_nonneg _) hb
    have hre0 : (∫ t : ℝ, triBump t * triBump (-t)).re =
        ∫ t : ℝ, (triBump t * triBump (-t)).re :=
      (Complex.reCLM.integral_comp_comm hint0).symm
    rw [hre0]
    have hre : (fun t : ℝ => (triBump t * triBump (-t)).re) =
        fun t => (max 0 (1 / 2 - |t|)) ^ 2 := by
      ext t; simp [triBump, abs_neg, sq]
    rw [hre]
    have hsub : ∫ _ in Set.Icc (-1 / 4 : ℝ) (1 / 4), (1 / 16 : ℝ) ≤
        ∫ t : ℝ, (max 0 (1 / 2 - |t|)) ^ 2 := by
      have hint_sq : Integrable (fun t : ℝ => (max 0 (1 / 2 - |t|)) ^ 2) := by
        have h1 : Integrable (fun t : ℝ => (triBump t * triBump (-t)).re) :=
          Complex.reCLM.integrable_comp hint0
        exact h1.congr (ae_of_all _ fun t => by simp [triBump, abs_neg, sq])
      calc ∫ _ in Set.Icc (-1 / 4 : ℝ) (1 / 4), (1 / 16 : ℝ)
          ≤ ∫ t in Set.Icc (-1 / 4 : ℝ) (1 / 4), (max 0 (1 / 2 - |t|)) ^ 2 := by
            refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne)) hint_sq.integrableOn
              measurableSet_Icc fun t ht => ?_
            have habs : |t| ≤ 1 / 4 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
            have hge : (1 / 4 : ℝ) ≤ max 0 (1 / 2 - |t|) := le_trans (by linarith) (le_max_right _ _)
            nlinarith
        _ ≤ ∫ t : ℝ, (max 0 (1 / 2 - |t|)) ^ 2 :=
            setIntegral_le_integral hint_sq (ae_of_all _ fun _ => sq_nonneg _)
    have hval : ∫ _ in Set.Icc (-1 / 4 : ℝ) (1 / 4), (1 / 16 : ℝ) = 1 / 32 := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def,
        Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]; norm_num
    linarith
  let Z : ℝ := (h 0).re
  have hZ : 0 < Z := hh0_pos
  have h_mass : ∫ ξ : ℝ, (𝓕 triBump ξ).re ^ 2 = Z := by
    have h0 := hinv 0
    rw [Real.fourierInv_eq'] at h0
    simp_rw [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      one_smul, hFh] at h0
    have hre : Complex.reCLM (∫ v : ℝ, (((𝓕 triBump v).re ^ 2 : ℝ) : ℂ)) = Z := by
      have h1 : (fun v : ℝ => ((𝓕 triBump v).re ^ 2 : ℂ)) =
          fun v => (((𝓕 triBump v).re ^ 2 : ℝ) : ℂ) := by ext v; push_cast; rfl
      rw [h1] at h0
      exact congrArg Complex.reCLM h0
    have hcomm := Complex.reCLM.integral_comp_comm hFh_real_int.ofReal
    have h1 := hcomm.trans hre
    exact h1
  let p1 : ℝ → ℝ := fun t => (2 * Real.pi * Z)⁻¹ * (𝓕 triBump (t / (2 * Real.pi))).re ^ 2
  have hp1_nonneg : ∀ t, 0 ≤ p1 t := fun t => by dsimp only [p1]; positivity
  have hp1_int : Integrable p1 := by
    dsimp only [p1]
    have hcomp : Integrable (fun t : ℝ => (𝓕 triBump ((2 * Real.pi)⁻¹ * t)).re ^ 2) :=
      hFh_real_int.comp_mul_left' (by positivity : (2 * Real.pi)⁻¹ ≠ 0)
    exact (hcomp.congr (ae_of_all _ fun t => by rw [div_eq_inv_mul])).const_mul _
  have hp1_one : ∫ t : ℝ, p1 t = 1 := by
    dsimp only [p1]
    rw [integral_const_mul]
    have hcomp := Measure.integral_comp_div (fun ξ => (𝓕 triBump ξ).re ^ 2) (2 * Real.pi)
    rw [hcomp, abs_of_pos (by positivity : 0 < 2 * Real.pi), smul_eq_mul, h_mass]
    field_simp [hZ.ne', Real.pi_pos.ne']
  have hp1_sq_int : Integrable (fun t : ℝ => t ^ 2 * p1 t) := by
    have heq : (fun t : ℝ => t ^ 2 * p1 t) =
        fun t => (2 * Real.pi * Z)⁻¹ *
          ((2 * Real.pi * ((2 * Real.pi)⁻¹ * t)) ^ 2 * (𝓕 triBump ((2 * Real.pi)⁻¹ * t)).re ^ 2) := by
      ext t; dsimp only [p1]; rw [div_eq_inv_mul]; field_simp [Real.pi_pos.ne']
    rw [heq]
    exact (hFh_sq_int.comp_mul_left' (by positivity : (2 * Real.pi)⁻¹ ≠ 0)).const_mul _
  let C_kern : ℝ := (∫ t : ℝ, t ^ 2 * p1 t) + 1
  have hC_pos : 0 < C_kern := by
    have hnn : 0 ≤ ∫ t : ℝ, t ^ 2 * p1 t :=
      integral_nonneg fun t => mul_nonneg (sq_nonneg t) (hp1_nonneg t)
    linarith
  refine ⟨C_kern, hC_pos, fun A hA => ?_⟩
  let p : ℝ → ℝ := fun t => A * p1 (A * t)
  refine ⟨p, fun t => mul_nonneg hA.le (hp1_nonneg _), ?_, ?_, ?_, ?_, ?_⟩
  · exact (hp1_int.comp_mul_left' hA.ne').const_mul A
  · dsimp only [p]
    rw [integral_const_mul, Measure.integral_comp_mul_left p1 A,
      abs_inv, abs_of_pos hA, smul_eq_mul, hp1_one]
    field_simp [hA.ne']
  · have heq : (fun t : ℝ => t ^ 2 * p t) = fun t => A⁻¹ * ((A * t) ^ 2 * p1 (A * t)) := by
      ext t; dsimp only [p]; field_simp [hA.ne']
    rw [heq]
    exact (hp1_sq_int.comp_mul_left' hA.ne').const_mul A⁻¹
  · have heq : (fun t : ℝ => t ^ 2 * p t) = fun t => A⁻¹ * ((A * t) ^ 2 * p1 (A * t)) := by
      ext t; dsimp only [p]; field_simp [hA.ne']
    rw [heq, integral_const_mul,
      Measure.integral_comp_mul_left (fun u => u ^ 2 * p1 u) A, abs_inv, abs_of_pos hA, smul_eq_mul]
    have hle : ∫ u : ℝ, u ^ 2 * p1 u ≤ C_kern := by dsimp only [C_kern]; linarith
    calc A⁻¹ * (A⁻¹ * ∫ u : ℝ, u ^ 2 * p1 u) = (∫ u : ℝ, u ^ 2 * p1 u) / A ^ 2 := by
          field_simp [hA.ne']
      _ ≤ C_kern / A ^ 2 := div_le_div_of_nonneg_right hle (by positivity)
  · intro ω hω
    have heq : (fun t : ℝ => (p t : ℂ) * Complex.exp (Complex.I * (ω * t : ℝ))) =
        fun t => (A : ℂ) * ((p1 (A * t) : ℂ) * Complex.exp (Complex.I * ((ω / A) * (A * t) : ℝ))) := by
      ext t; dsimp only [p]
      have : ω / A * (A * t) = ω * t := by field_simp [hA.ne']
      rw [this]; push_cast; ring
    rw [heq, integral_const_mul,
      Measure.integral_comp_mul_left
        (fun u : ℝ => (p1 u : ℂ) * Complex.exp (Complex.I * ((ω / A) * u : ℝ))) A]
    have hvan : ∫ u : ℝ, (p1 u : ℂ) * Complex.exp (Complex.I * ((ω / A) * u : ℝ)) = 0 := by
      have hdiv : (fun u : ℝ => (p1 u : ℂ) * Complex.exp (Complex.I * ((ω / A) * u : ℝ))) =
          fun u => ((2 * Real.pi * Z)⁻¹ : ℂ) *
            (((𝓕 triBump (u / (2 * Real.pi))).re ^ 2 : ℂ) *
              Complex.exp (↑(2 * Real.pi * (u / (2 * Real.pi)) * (ω / A)) * Complex.I)) := by
        ext u; dsimp only [p1]
        have h1 : 2 * Real.pi * (u / (2 * Real.pi)) * (ω / A) = ω / A * u := by
          field_simp [Real.pi_pos.ne']
        rw [h1, mul_comm Complex.I]; push_cast; ring
      rw [hdiv, integral_const_mul,
        Measure.integral_comp_div
          (fun ξ : ℝ => ((𝓕 triBump ξ).re ^ 2 : ℂ) *
            Complex.exp (↑(2 * Real.pi * ξ * (ω / A)) * Complex.I)) (2 * Real.pi)]
      have hinv_eq : ∫ ξ : ℝ, ((𝓕 triBump ξ).re ^ 2 : ℂ) *
            Complex.exp (↑(2 * Real.pi * ξ * (ω / A)) * Complex.I) =
          𝓕⁻ (𝓕 h) (ω / A) := by
        rw [Real.fourierInv_eq']
        congr 1; ext ξ
        have hin : inner ℝ ξ (ω / A) = (ω / A) * ξ := rfl
        rw [hFh ξ, hin, smul_eq_mul, mul_comm]
        congr 1; congr 1; push_cast; ring
      rw [hinv_eq, hinv (ω / A)]
      have hgt : 1 < |ω / A| := by
        rw [abs_div, abs_of_pos hA, one_lt_div hA]; exact hω
      rw [hh_zero (ω / A) hgt]; simp
    rw [hvan]; simp

/-- Recursive `m`-fold uniform smoothing of the indicator `1_{[0, ∞)}`. -/
private def smoothStep (δ : ℝ) : ℕ → ℝ → ℝ
  | 0, k => if 0 ≤ k then 1 else 0
  | m + 1, k => δ⁻¹ * ∫ t in Set.Icc 0 δ, smoothStep δ m (k - t)

private lemma smoothStep_one {δ : ℝ} (hδ : 0 < δ) (k : ℝ) :
    smoothStep δ 1 k = max 0 (min 1 (k / δ)) := by
  unfold smoothStep
  have h0 : (fun t : ℝ => smoothStep δ 0 (k - t)) =
      (Set.Iic k).indicator (fun _ => (1 : ℝ)) := by
    ext t; simp [smoothStep, Set.indicator, sub_nonneg]
  have hinter : Set.Icc 0 δ ∩ Set.Iic k = Set.Icc 0 (min δ k) := by
    ext t; simp [and_assoc]
  rw [h0, MeasureTheory.setIntegral_indicator measurableSet_Iic,
    MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, hinter]
  by_cases hk0 : k ≤ 0
  · have hmin : min δ k = k := min_eq_right (le_trans hk0 hδ.le)
    rw [hmin, Measure.real_def, Real.volume_Icc, ENNReal.ofReal_eq_zero.mpr (by linarith),
      ENNReal.toReal_zero, mul_zero]
    have hdiv : k / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hk0 hδ.le
    rw [min_eq_right (by linarith), max_eq_left hdiv]
  · have hkpos : 0 < k := not_le.mp hk0
    by_cases hkd : k ≤ δ
    · rw [min_eq_right hkd, Measure.real_def, Real.volume_Icc, sub_zero,
        ENNReal.toReal_ofReal hkpos.le, ← div_eq_inv_mul]
      have hdiv0 : 0 ≤ k / δ := div_nonneg hkpos.le hδ.le
      have hdiv1 : k / δ ≤ 1 := (div_le_one hδ).mpr hkd
      rw [min_eq_right hdiv1, max_eq_right hdiv0]
    · have hkgt : δ < k := not_le.mp hkd
      rw [min_eq_left hkgt.le, Measure.real_def, Real.volume_Icc, sub_zero,
        ENNReal.toReal_ofReal hδ.le, inv_mul_cancel₀ hδ.ne']
      have hdiv1 : 1 ≤ k / δ := (one_le_div hδ).mpr hkgt.le
      rw [min_eq_left hdiv1, max_eq_right zero_le_one]

private lemma smoothStep_continuous_and_bounds {δ : ℝ} (hδ : 0 < δ) :
    ∀ m : ℕ, (m = 0 ∨ Continuous (smoothStep δ m)) ∧
      (∀ k, 0 ≤ smoothStep δ m k ∧ smoothStep δ m k ≤ 1) ∧
      (∀ k, k < 0 → smoothStep δ m k = 0) ∧
      (∀ k, (m : ℝ) * δ ≤ k → smoothStep δ m k = 1)
  | 0 => by
    refine ⟨Or.inl rfl, fun k => ?_, fun k hk => ?_, fun k hk => ?_⟩
    · unfold smoothStep; split_ifs <;> norm_num
    · unfold smoothStep; simp [not_le.mpr hk]
    · unfold smoothStep; simp at hk; simp [hk]
  | 1 => by
    have hcont : Continuous (smoothStep δ 1) := by
      have : smoothStep δ 1 = fun k => max 0 (min 1 (k / δ)) := funext (smoothStep_one hδ)
      rw [this]; fun_prop
    refine ⟨Or.inr hcont, fun k => ?_, fun k hk => ?_, fun k hk => ?_⟩
    · rw [smoothStep_one hδ]
      exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    · rw [smoothStep_one hδ]
      have hdiv : k / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hk.le hδ.le
      rw [min_eq_right (by linarith), max_eq_left hdiv]
    · rw [smoothStep_one hδ]
      simp only [Nat.cast_one, one_mul] at hk
      have hdiv : 1 ≤ k / δ := (one_le_div hδ).mpr hk
      rw [min_eq_left hdiv, max_eq_right zero_le_one]
  | m + 2 => by
    obtain ⟨hcont_or, hb, hzero, hone⟩ := smoothStep_continuous_and_bounds hδ (m + 1)
    have hcont_prev : Continuous (smoothStep δ (m + 1)) := hcont_or.resolve_left (by omega)
    have hcont : Continuous (smoothStep δ (m + 2)) := by
      have hdef : smoothStep δ (m + 2) = fun k => δ⁻¹ * ∫ t in Set.Icc 0 δ, smoothStep δ (m + 1) (k - t) :=
        rfl
      rw [hdef]
      refine continuous_const.mul ?_
      refine continuous_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_ ?_ ?_
      · intro k
        exact (hcont_prev.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      · intro k
        exact ae_of_all _ fun t => by
          rw [Real.norm_of_nonneg (hb _).1]; exact (hb _).2
      · exact integrableOn_const (by simp)
      · exact ae_of_all _ fun t => hcont_prev.comp (continuous_id.sub continuous_const)
    refine ⟨Or.inr hcont, fun k => ?_, fun k hk => ?_, fun k hk => ?_⟩
    · change 0 ≤ δ⁻¹ * ∫ t in Set.Icc 0 δ, smoothStep δ (m + 1) (k - t) ∧
          δ⁻¹ * ∫ t in Set.Icc 0 δ, smoothStep δ (m + 1) (k - t) ≤ 1
      have hint : IntegrableOn (fun t : ℝ => smoothStep δ (m + 1) (k - t)) (Set.Icc 0 δ) :=
        (hcont_prev.comp (continuous_const.sub continuous_id)).continuousOn.integrableOn_Icc
      constructor
      · exact mul_nonneg (inv_nonneg.mpr hδ.le) (setIntegral_nonneg measurableSet_Icc fun t _ => (hb _).1)
      · have hle : ∫ t in Set.Icc 0 δ, smoothStep δ (m + 1) (k - t) ≤
            ∫ _ in Set.Icc 0 δ, (1 : ℝ) :=
          setIntegral_mono_on hint (integrableOn_const (by simp)) measurableSet_Icc fun t _ => (hb _).2
        have hconst : ∫ _ in Set.Icc 0 δ, (1 : ℝ) = δ := by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
            Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hδ.le]
        rw [hconst] at hle
        calc δ⁻¹ * ∫ t in Set.Icc 0 δ, smoothStep δ (m + 1) (k - t) ≤ δ⁻¹ * δ :=
              mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hδ.le)
          _ = 1 := inv_mul_cancel₀ hδ.ne'
    · change δ⁻¹ * ∫ t in Set.Icc 0 δ, smoothStep δ (m + 1) (k - t) = 0
      have h0 : ∀ t ∈ Set.Icc 0 δ, smoothStep δ (m + 1) (k - t) = 0 := fun t ht =>
        hzero (k - t) (by linarith [ht.1])
      rw [setIntegral_eq_zero_of_forall_eq_zero h0, mul_zero]
    · change δ⁻¹ * ∫ t in Set.Icc 0 δ, smoothStep δ (m + 1) (k - t) = 1
      have h1 : Set.EqOn (fun t : ℝ => smoothStep δ (m + 1) (k - t)) (fun _ => 1) (Set.Icc 0 δ) :=
        fun t ht => by
          refine hone (k - t) ?_
          push_cast at hk ⊢; linarith [ht.2]
      rw [setIntegral_congr_fun measurableSet_Icc h1, MeasureTheory.setIntegral_const, smul_eq_mul,
        mul_one, Measure.real_def, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hδ.le,
        inv_mul_cancel₀ hδ.ne']

/-- Fourier inversion representation of the smoothed step function `ρ(k)` from `main.tex`. -/
theorem exists_smooth_cutoff {x η : ℝ} (hx : 0 < x) (hη0 : 0 < η) (hη1 : η < 1 / 4)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ ρ : ℝ → ℝ,
      (∀ k, 0 ≤ ρ k ∧ ρ k ≤ 1) ∧
      (∀ k, k < (1 - 2 * η) * x → ρ k = 0) ∧
      (∀ k, (1 - η) * x ≤ k → ρ k = 1) ∧
      let δ := η * x / m
      let φ : ℝ → ℂ := fun ξ =>
        let ζ : ℂ := (x : ℂ) + ↑(2 * Real.pi * ξ) * Complex.I
        Complex.exp (-(ζ * ((1 - 2 * η) * x : ℝ))) / ζ *
          ((1 - Complex.exp (-(ζ * (δ : ℝ)))) / (ζ * (δ : ℝ))) ^ m
      (∀ ξ : ℝ, ‖φ ξ‖ ≤ Real.exp (-(1 - 2 * η) * x ^ 2) / x) ∧
      (∀ ξ : ℝ, ξ ≠ 0 →
        ‖φ ξ‖ ≤ Real.exp (-(1 - 2 * η) * x ^ 2) *
          (2 / (|2 * Real.pi * ξ| * δ)) ^ m / |2 * Real.pi * ξ|) ∧
      (∀ k : ℝ, (ρ k : ℂ) = ∫ ξ : ℝ, Complex.exp (((x : ℂ) + ↑(2 * Real.pi * ξ) * Complex.I) * (k : ℂ)) * φ ξ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  let δ : ℝ := η * x / m
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  let a : ℝ := (1 - 2 * η) * x
  let ρ : ℝ → ℝ := fun k => smoothStep δ m (k - a)
  obtain ⟨hcont_or, hb, hzero, hone⟩ := smoothStep_continuous_and_bounds hδ m
  have hcont_m : Continuous (smoothStep δ m) := hcont_or.resolve_left (by omega)
  let damped : ℕ → ℝ → ℂ := fun j k => (Real.exp (-x * k) * smoothStep δ j k : ℝ)
  let dampedUnif : ℝ → ℂ := fun t =>
    if 0 ≤ t ∧ t ≤ δ then ((δ⁻¹ * Real.exp (-x * t) : ℝ) : ℂ) else 0
  have hdamped_int : ∀ j : ℕ, Integrable (damped j) := by
    intro j
    obtain ⟨hcj, hbj, hzj, _⟩ := smoothStep_continuous_and_bounds hδ j
    have hmeas : AEStronglyMeasurable (damped j) volume := by
      cases hcj with
      | inl hj0 =>
        subst hj0
        have : damped 0 = (Set.Ici (0 : ℝ)).indicator (fun k => (Real.exp (-x * k) : ℂ)) := by
          ext k; simp only [damped, smoothStep, Set.indicator, Set.mem_Ici]
          split_ifs <;> simp
        rw [this]
        exact (Continuous.aestronglyMeasurable (by fun_prop)).indicator measurableSet_Ici
      | inr hcont_j =>
        have hc : Continuous (damped j) :=
          Complex.continuous_ofReal.comp ((Real.continuous_exp.comp (by fun_prop)).mul hcont_j)
        exact hc.aestronglyMeasurable
    have hdom : Integrable ((Set.Ici (0 : ℝ)).indicator (fun k : ℝ => Real.exp (-x * k))) := by
      rw [integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
      exact integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hx) 0
    refine hdom.mono' hmeas (ae_of_all _ fun k => ?_)
    by_cases hk : 0 ≤ k
    · rw [Set.indicator_of_mem hk, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hbj k).1)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (hbj k).2
    · rw [Set.indicator_of_notMem hk]
      simp [damped, hzj k (lt_of_not_ge hk)]
  have hdampedUnif_int : Integrable dampedUnif := by
    have heq : dampedUnif =
        (Set.Icc 0 δ).indicator (fun t : ℝ => ((δ⁻¹ * Real.exp (-x * t) : ℝ) : ℂ)) := by
      ext t; simp [dampedUnif, Set.indicator, Set.mem_Icc]
    rw [heq, integrable_indicator_iff measurableSet_Icc]
    exact (Continuous.continuousOn (by fun_prop)).integrableOn_Icc
  have hconv : ∀ j : ℕ, damped (j + 1) =
      dampedUnif ⋆[ContinuousLinearMap.mul ℂ ℂ] damped j := by
    intro j; ext k
    change ((Real.exp (-x * k) * (δ⁻¹ * ∫ t in Set.Icc 0 δ, smoothStep δ j (k - t)) : ℝ) : ℂ) =
      ∫ t : ℝ, dampedUnif t * damped j (k - t)
    have hsupp : ∀ t : ℝ, t ∉ Set.Icc 0 δ → dampedUnif t * damped j (k - t) = 0 := by
      intro t ht
      have hnot : ¬ (0 ≤ t ∧ t ≤ δ) := ht
      simp [dampedUnif, hnot]
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
    have heq : Set.EqOn (fun t : ℝ => dampedUnif t * damped j (k - t))
        (fun t : ℝ => (((Real.exp (-x * k) * δ⁻¹) * smoothStep δ j (k - t) : ℝ) : ℂ))
        (Set.Icc 0 δ) := by
      intro t ht; dsimp only
      simp only [dampedUnif, damped, ht.1, ht.2, and_self, ↓reduceIte]
      have hexp : Real.exp (-x * t) * Real.exp (-x * (k - t)) = Real.exp (-x * k) := by
        rw [← Real.exp_add]; congr 1; ring
      have hreal : (δ⁻¹ * Real.exp (-x * t)) * (Real.exp (-x * (k - t)) * smoothStep δ j (k - t)) =
          (Real.exp (-x * k) * δ⁻¹) * smoothStep δ j (k - t) := by
        calc (δ⁻¹ * Real.exp (-x * t)) * (Real.exp (-x * (k - t)) * smoothStep δ j (k - t))
            = δ⁻¹ * (Real.exp (-x * t) * Real.exp (-x * (k - t))) * smoothStep δ j (k - t) := by ring
          _ = (Real.exp (-x * k) * δ⁻¹) * smoothStep δ j (k - t) := by rw [hexp]; ring
      exact_mod_cast hreal
    have hint_real : IntegrableOn (fun t : ℝ => (Real.exp (-x * k) * δ⁻¹) * smoothStep δ j (k - t))
        (Set.Icc 0 δ) := by
      obtain ⟨hcj, _, _, _⟩ := smoothStep_continuous_and_bounds hδ j
      cases hcj with
      | inl hj0 =>
        subst hj0
        have h1 : (fun t : ℝ => (Real.exp (-x * k) * δ⁻¹) * smoothStep δ 0 (k - t)) =
            (Set.Iic k).indicator (fun _ => Real.exp (-x * k) * δ⁻¹) := by
          ext t; simp [smoothStep, Set.indicator, sub_nonneg]
        rw [h1]
        exact (integrableOn_const (by simp)).indicator measurableSet_Iic
      | inr hcont_j =>
        exact (continuous_const.mul (hcont_j.comp (continuous_const.sub continuous_id))).continuousOn.integrableOn_Icc
    rw [setIntegral_congr_fun measurableSet_Icc heq]
    have hcomm := Complex.ofRealCLM.integral_comp_comm hint_real
    have hmul := integral_const_mul (Real.exp (-x * k) * δ⁻¹)
      (fun t : ℝ => smoothStep δ j (k - t)) (μ := volume.restrict (Set.Icc 0 δ))
    calc ((Real.exp (-x * k) * (δ⁻¹ * ∫ t in Set.Icc 0 δ, smoothStep δ j (k - t)) : ℝ) : ℂ)
        = Complex.ofRealCLM (∫ t in Set.Icc 0 δ, (Real.exp (-x * k) * δ⁻¹) * smoothStep δ j (k - t)) := by
            rw [hmul, Complex.ofRealCLM_apply]; congr 1; ring
      _ = ∫ t in Set.Icc 0 δ, ((Real.exp (-x * k) * δ⁻¹ * smoothStep δ j (k - t) : ℝ) : ℂ) := by
            simpa [Complex.ofRealCLM_apply] using hcomm.symm
  have hF0 : ∀ ξ : ℝ, 𝓕 (damped 0) ξ = ((x : ℂ) + ↑(2 * Real.pi * ξ) * Complex.I)⁻¹ := by
    intro ξ
    rw [Real.fourier_real_eq_integral_exp_smul]
    simp_rw [smul_eq_mul]
    have hsupp : ∀ v : ℝ, v ∉ Set.Ici (0 : ℝ) →
        Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) * damped 0 v = 0 := by
      intro v hv
      have hlt : ¬ (0 ≤ v) := hv
      simp [damped, smoothStep, hlt]
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
      MeasureTheory.integral_Ici_eq_integral_Ioi]
    have heq : Set.EqOn
        (fun v : ℝ => Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) * damped 0 v)
        (fun v : ℝ => Complex.exp (-(((x : ℂ) + ↑(2 * Real.pi * ξ) * Complex.I) * (v : ℂ))))
        (Set.Ioi 0) := by
      intro v hv; dsimp only [damped, smoothStep]
      rw [ite_eq_left hv.le, mul_one, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq]
    exact integral_cexp_neg_Ioi (by simp [hx])
  have hFu : ∀ ξ : ℝ, 𝓕 dampedUnif ξ =
      (1 - Complex.exp (-(((x : ℂ) + ↑(2 * Real.pi * ξ) * Complex.I) * (δ : ℝ)))) /
        (((x : ℂ) + ↑(2 * Real.pi * ξ) * Complex.I) * (δ : ℝ)) := by
    intro ξ
    let ζ : ℂ := (x : ℂ) + ↑(2 * Real.pi * ξ) * Complex.I
    have hζ0 : ζ ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp [ζ] at this; linarith
    rw [Real.fourier_real_eq_integral_exp_smul]
    simp_rw [smul_eq_mul]
    have hsupp : ∀ v : ℝ, v ∉ Set.Icc 0 δ →
        Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) * dampedUnif v = 0 := by
      intro v hv
      have hnot : ¬ (0 ≤ v ∧ v ≤ δ) := hv
      simp [dampedUnif, hnot]
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hδ.le]
    have heq : Set.EqOn
        (fun v : ℝ => Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) * dampedUnif v)
        (fun v : ℝ => (δ⁻¹ : ℂ) * Complex.exp (-(ζ * (v : ℂ))))
        (Set.uIcc 0 δ) := by
      intro v hv
      rw [Set.uIcc_of_le hδ.le] at hv
      dsimp only [dampedUnif]
      rw [ite_eq_left ⟨hv.1, hv.2⟩]
      push_cast
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2; dsimp only [ζ]; push_cast; ring
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul]
    have hderiv : ∀ v : ℝ,
        HasDerivAt (fun s : ℝ => -ζ⁻¹ * Complex.exp (-(ζ * (s : ℂ))))
          (Complex.exp (-(ζ * (v : ℂ)))) v := by
      intro v
      have hc : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) v := Complex.ofRealCLM.hasDerivAt
      have h1 : HasDerivAt (fun s : ℝ => -(ζ * (s : ℂ))) (-ζ) v := by
        have h0 : HasDerivAt (fun s : ℝ => ζ * (s : ℂ)) ζ v := by simpa using hc.const_mul ζ
        exact h0.neg
      convert (h1.cexp.const_mul (-ζ⁻¹)) using 1; field_simp [hζ0]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hderiv v)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one]
    have hδC : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
    change (δ⁻¹ : ℂ) * (-ζ⁻¹ * Complex.exp (-(ζ * (δ : ℂ))) - -ζ⁻¹) =
      (1 - Complex.exp (-(ζ * (δ : ℂ)))) / (ζ * (δ : ℂ))
    field_simp [hζ0, hδC]; ring
  have hFm : ∀ j : ℕ, ∀ ξ : ℝ, 𝓕 (damped j) ξ = 𝓕 (damped 0) ξ * (𝓕 dampedUnif ξ) ^ j := by
    intro j
    induction j with
    | zero => intro ξ; simp
    | succ j ih =>
      intro ξ
      rw [hconv j, Real.fourier_mul_convolution_eq hdampedUnif_int (hdamped_int j) ξ, ih ξ]
      ring
  have hFu_le_one : ∀ ξ : ℝ, ‖𝓕 dampedUnif ξ‖ ≤ 1 := by
    intro ξ
    calc ‖𝓕 dampedUnif ξ‖ ≤ ∫ v : ℝ, ‖dampedUnif v‖ := Real.norm_fourier_le_integral_norm _ _
      _ ≤ ∫ _ in Set.Icc 0 δ, δ⁻¹ := by
          have hsupp : ∀ v : ℝ, v ∉ Set.Icc 0 δ → ‖dampedUnif v‖ = 0 := by
            intro v hv
            have hnot : ¬ (0 ≤ v ∧ v ≤ δ) := hv
            simp [dampedUnif, hnot]
          rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
          refine setIntegral_mono_on (hdampedUnif_int.norm.integrableOn)
            (integrableOn_const (by simp)) measurableSet_Icc fun v hv => ?_
          simp only [dampedUnif, hv.1, hv.2, and_self, ↓reduceIte, Complex.norm_real,
            Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hδ.le) (Real.exp_pos _).le)]
          have hexp : Real.exp (-x * v) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hv.1])
          exact mul_le_of_le_one_right (inv_nonneg.mpr hδ.le) hexp
      _ = 1 := by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def,
            Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hδ.le, mul_inv_cancel₀ hδ.ne']
  have hFu_decay : ∀ ξ : ℝ, ξ ≠ 0 → ‖𝓕 dampedUnif ξ‖ ≤ 2 / (|2 * Real.pi * ξ| * δ) := by
    intro ξ hξ
    rw [hFu ξ, norm_div]
    let ζ : ℂ := (x : ℂ) + ↑(2 * Real.pi * ξ) * Complex.I
    have hnum : ‖1 - Complex.exp (-(ζ * (δ : ℝ)))‖ ≤ 2 := by
      calc ‖1 - Complex.exp (-(ζ * (δ : ℝ)))‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-(ζ * (δ : ℝ)))‖ :=
            norm_sub_le _ _
        _ = 1 + Real.exp (-(x * δ)) := by
            rw [norm_one, Complex.norm_exp]; simp [ζ]
        _ ≤ 1 + 1 := by linarith [Real.exp_le_one_iff.mpr (by nlinarith : -(x * δ) ≤ 0)]
        _ = 2 := by norm_num
    have hden : |2 * Real.pi * ξ| * δ ≤ ‖ζ * (δ : ℝ)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
      refine mul_le_mul_of_nonneg_right ?_ hδ.le
      have him : ζ.im = 2 * Real.pi * ξ := by simp [ζ]
      rw [← him]; exact Complex.abs_im_le_norm ζ
    have hpos : 0 < |2 * Real.pi * ξ| * δ := by positivity
    calc ‖1 - Complex.exp (-(ζ * (δ : ℝ)))‖ / ‖ζ * (δ : ℝ)‖
        ≤ 2 / ‖ζ * (δ : ℝ)‖ := div_le_div_of_nonneg_right hnum (norm_nonneg _)
      _ ≤ 2 / (|2 * Real.pi * ξ| * δ) := div_le_div_of_nonneg_left (by norm_num) hpos hden
  have hF0_bound : ∀ ξ : ℝ, ‖𝓕 (damped 0) ξ‖ ≤ x⁻¹ := by
    intro ξ
    rw [hF0 ξ, norm_inv]
    refine inv_anti₀ hx ?_
    have hle := Complex.abs_re_le_norm ((x : ℂ) + ↑(2 * Real.pi * ξ) * Complex.I)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, abs_of_pos hx] at hle
    exact hle
  have hF0_decay : ∀ ξ : ℝ, ξ ≠ 0 → ‖𝓕 (damped 0) ξ‖ ≤ |2 * Real.pi * ξ|⁻¹ := by
    intro ξ hξ
    rw [hF0 ξ, norm_inv]
    refine inv_anti₀ (by positivity) ?_
    have hle := Complex.abs_im_le_norm ((x : ℂ) + ↑(2 * Real.pi * ξ) * Complex.I)
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at hle
    exact hle
  have hFm_int : Integrable (𝓕 (damped m)) := by
    let C : ℝ := max (x⁻¹) ((2 / (2 * Real.pi * δ)) ^ m / (2 * Real.pi))
    have hC0 : 0 ≤ C := le_trans (by positivity) (le_max_left _ _)
    have hdom : Integrable (fun ξ : ℝ => (2 * C) * (1 + ξ ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.const_mul (2 * C)
    refine hdom.mono' (continuous_fourier_real (hdamped_int m)).aestronglyMeasurable
      (ae_of_all _ fun ξ => ?_)
    rw [hFm m ξ, norm_mul, norm_pow]
    by_cases hξ : |ξ| ≤ 1
    · have hsq : ξ ^ 2 ≤ 1 := by nlinarith [sq_abs ξ, abs_nonneg ξ]
      have hle : ‖𝓕 (damped 0) ξ‖ * ‖𝓕 dampedUnif ξ‖ ^ m ≤ C := by
        calc ‖𝓕 (damped 0) ξ‖ * ‖𝓕 dampedUnif ξ‖ ^ m
            ≤ x⁻¹ * 1 ^ m := mul_le_mul (hF0_bound ξ)
              (pow_le_pow_left₀ (norm_nonneg _) (hFu_le_one ξ) m) (by positivity) (by positivity)
          _ = x⁻¹ := by simp
          _ ≤ C := le_max_left _ _
      have h1 : C ≤ (2 * C) * (1 + ξ ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; nlinarith
      exact hle.trans h1
    · have hgt1 : 1 < |ξ| := not_le.mp hξ
      have hξ0 : ξ ≠ 0 := by intro h; simp [h] at hgt1; linarith
      have habs : |2 * Real.pi * ξ| = 2 * Real.pi * |ξ| := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      have hle1 : ‖𝓕 (damped 0) ξ‖ * ‖𝓕 dampedUnif ξ‖ ^ m ≤
          (2 / (2 * Real.pi * δ)) ^ m / (2 * Real.pi) * |ξ|⁻¹ ^ (m + 1) := by
        have h1 := hF0_decay ξ hξ0
        have h2 := hFu_decay ξ hξ0
        rw [habs] at h1 h2
        calc ‖𝓕 (damped 0) ξ‖ * ‖𝓕 dampedUnif ξ‖ ^ m
            ≤ (2 * Real.pi * |ξ|)⁻¹ * (2 / (2 * Real.pi * |ξ| * δ)) ^ m :=
              mul_le_mul h1 (pow_le_pow_left₀ (norm_nonneg _) h2 m) (by positivity) (by positivity)
          _ = (2 / (2 * Real.pi * δ)) ^ m / (2 * Real.pi) * |ξ|⁻¹ ^ (m + 1) := by
              have hpi0 : (2 * Real.pi) ≠ 0 := by positivity
              have hδ0 : δ ≠ 0 := hδ.ne'
              have hξa : |ξ| ≠ 0 := (abs_pos.mpr hξ0).ne'
              rw [pow_succ, inv_pow, div_pow, div_pow, mul_pow, mul_pow, mul_pow]
              field_simp [hpi0, hδ0, hξa]; ring
      have hpow : |ξ|⁻¹ ^ (m + 1) ≤ |ξ|⁻¹ ^ 2 := by
        exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hgt1.le) (by omega)
      have hinv_sq : |ξ|⁻¹ ^ 2 = (ξ ^ 2)⁻¹ := by rw [inv_pow, sq_abs]
      have h1sq : (ξ ^ 2)⁻¹ ≤ 2 * (1 + ξ ^ 2)⁻¹ := by
        have hsq : 1 < ξ ^ 2 := by nlinarith [sq_abs ξ, abs_nonneg ξ]
        rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      calc ‖𝓕 (damped 0) ξ‖ * ‖𝓕 dampedUnif ξ‖ ^ m
          ≤ (2 / (2 * Real.pi * δ)) ^ m / (2 * Real.pi) * (2 * (1 + ξ ^ 2)⁻¹) :=
            le_trans hle1 (mul_le_mul_of_nonneg_left
              (hpow.trans (by rw [hinv_sq]; exact h1sq)) (by positivity))
        _ ≤ C * (2 * (1 + ξ ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        _ = (2 * C) * (1 + ξ ^ 2)⁻¹ := by ring
  have hdamped_cont : Continuous (damped m) :=
    Complex.continuous_ofReal.comp ((Real.continuous_exp.comp (by fun_prop)).mul hcont_m)
  have hinv : ∀ u : ℝ, 𝓕⁻ (𝓕 (damped m)) u = damped m u := fun u =>
    congrFun (hdamped_cont.fourierInv_fourier_eq (hdamped_int m) hFm_int) u
  refine ⟨ρ, fun k => hb (k - a), fun k hk => hzero (k - a) (by dsimp only [a]; linarith),
    fun k hk => ?_, ?_, ?_, ?_⟩
  · refine hone (k - a) ?_
    have hmd : (m : ℝ) * δ = η * x := by dsimp only [δ]; field_simp [hm_pos.ne']
    dsimp only [a]; linarith
  · intro ξ
    dsimp only
    let ζ : ℂ := (x : ℂ) + ↑(2 * Real.pi * ξ) * Complex.I
    have hexp_norm : ‖Complex.exp (-(ζ * ((1 - 2 * η) * x : ℝ)))‖ = Real.exp (-(1 - 2 * η) * x ^ 2) := by
      rw [Complex.norm_exp]; simp [ζ]; ring
    have hprod : Complex.exp (-(ζ * ((1 - 2 * η) * x : ℝ))) / ζ *
          ((1 - Complex.exp (-(ζ * (δ : ℝ)))) / (ζ * (δ : ℝ))) ^ m =
        Complex.exp (-(ζ * ((1 - 2 * η) * x : ℝ))) * (𝓕 (damped 0) ξ * (𝓕 dampedUnif ξ) ^ m) := by
      rw [hF0 ξ, hFu ξ]; ring
    rw [hprod, norm_mul, norm_mul, norm_pow, hexp_norm, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    calc ‖𝓕 (damped 0) ξ‖ * ‖𝓕 dampedUnif ξ‖ ^ m ≤ x⁻¹ * 1 ^ m :=
          mul_le_mul (hF0_bound ξ) (pow_le_pow_left₀ (norm_nonneg _) (hFu_le_one ξ) m)
            (by positivity) (by positivity)
      _ = x⁻¹ := by simp
  · intro ξ hξ
    dsimp only
    let ζ : ℂ := (x : ℂ) + ↑(2 * Real.pi * ξ) * Complex.I
    have hexp_norm : ‖Complex.exp (-(ζ * ((1 - 2 * η) * x : ℝ)))‖ = Real.exp (-(1 - 2 * η) * x ^ 2) := by
      rw [Complex.norm_exp]; simp [ζ]; ring
    have hprod : Complex.exp (-(ζ * ((1 - 2 * η) * x : ℝ))) / ζ *
          ((1 - Complex.exp (-(ζ * (δ : ℝ)))) / (ζ * (δ : ℝ))) ^ m =
        Complex.exp (-(ζ * ((1 - 2 * η) * x : ℝ))) * (𝓕 (damped 0) ξ * (𝓕 dampedUnif ξ) ^ m) := by
      rw [hF0 ξ, hFu ξ]; ring
    rw [hprod, norm_mul, norm_mul, norm_pow, hexp_norm]
    calc Real.exp (-(1 - 2 * η) * x ^ 2) * (‖𝓕 (damped 0) ξ‖ * ‖𝓕 dampedUnif ξ‖ ^ m)
        ≤ Real.exp (-(1 - 2 * η) * x ^ 2) * (|2 * Real.pi * ξ|⁻¹ * (2 / (|2 * Real.pi * ξ| * δ)) ^ m) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (hF0_decay ξ hξ) (pow_le_pow_left₀ (norm_nonneg _) (hFu_decay ξ hξ) m)
              (by positivity) (by positivity))
            (Real.exp_pos _).le
      _ = Real.exp (-(1 - 2 * η) * x ^ 2) * (2 / (|2 * Real.pi * ξ| * δ)) ^ m / |2 * Real.pi * ξ| := by
          ring
  · intro k
    have hk := hinv (k - a)
    rw [Real.fourierInv_eq'] at hk
    have hrho : (ρ k : ℂ) = Complex.exp ((x : ℂ) * ((k - a : ℝ) : ℂ)) * damped m (k - a) := by
      dsimp only [ρ, damped]
      rw [Complex.ofReal_mul, Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add]
      have : (x : ℂ) * ((k - a : ℝ) : ℂ) + ((-x * (k - a) : ℝ) : ℂ) = 0 := by push_cast; ring
      rw [this, Complex.exp_zero, one_mul]
    rw [hrho, ← hk, ← MeasureTheory.integral_const_mul]
    congr 1; ext ξ
    have hin : inner ℝ ξ (k - a) = (k - a) * ξ := rfl
    rw [hFm m ξ, hF0 ξ, hFu ξ, hin, smul_eq_mul]
    dsimp only [a]
    set ζ : ℂ := (x : ℂ) + ↑(2 * Real.pi * ξ) * Complex.I
    have hexp_eq : Complex.exp ((x : ℂ) * ((k - (1 - 2 * η) * x : ℝ) : ℂ)) *
        Complex.exp (↑(2 * Real.pi * ((k - (1 - 2 * η) * x) * ξ)) * Complex.I) =
        Complex.exp (ζ * (k : ℂ)) * Complex.exp (-(ζ * (((1 - 2 * η) * x : ℝ) : ℂ))) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; dsimp only [ζ]; push_cast; ring
    calc Complex.exp ((x : ℂ) * ((k - (1 - 2 * η) * x : ℝ) : ℂ)) *
          (Complex.exp (↑(2 * Real.pi * ((k - (1 - 2 * η) * x) * ξ)) * Complex.I) *
            (ζ⁻¹ * ((1 - Complex.exp (-(ζ * (δ : ℝ)))) / (ζ * (δ : ℝ))) ^ m))
        = (Complex.exp ((x : ℂ) * ((k - (1 - 2 * η) * x : ℝ) : ℂ)) *
            Complex.exp (↑(2 * Real.pi * ((k - (1 - 2 * η) * x) * ξ)) * Complex.I)) *
            (ζ⁻¹ * ((1 - Complex.exp (-(ζ * (δ : ℝ)))) / (ζ * (δ : ℝ))) ^ m) := by ring
      _ = Complex.exp (ζ * (k : ℂ)) *
            (Complex.exp (-(ζ * (((1 - 2 * η) * x : ℝ) : ℂ))) / ζ *
              ((1 - Complex.exp (-(ζ * (δ : ℝ)))) / (ζ * (δ : ℝ))) ^ m) := by
          rw [hexp_eq]; ring

/-! ### Section 3: The smoothing estimate (Eq. `smoothLaw`) -/

/-- Elementary algebraic bound `‖1 + D‖ ≤ 1 + Re D + (Im D)² / 2 + ‖D‖³` for `‖D‖ ≤ 1 / 2`. -/
lemma norm_one_add_le_quadratic {D : ℂ} (hD : ‖D‖ ≤ 1 / 2) :
    ‖1 + D‖ ≤ 1 + D.re + D.im ^ 2 / 2 + ‖D‖ ^ 3 := by
  have ha : |D.re| ≤ ‖D‖ := Complex.abs_re_le_norm D
  have hb : |D.im| ≤ ‖D‖ := Complex.abs_im_le_norm D
  have h1a : 1 / 2 ≤ 1 + D.re := by linarith [neg_abs_le D.re]
  have h1a_pos : 0 < 1 + D.re := by linarith
  have hnorm : ‖1 + D‖ = Real.sqrt ((1 + D.re) ^ 2 + D.im ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]
  have hsqrt : Real.sqrt ((1 + D.re) ^ 2 + D.im ^ 2) ≤ (1 + D.re) + D.im ^ 2 / (2 * (1 + D.re)) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hsq : ((1 + D.re) + D.im ^ 2 / (2 * (1 + D.re))) ^ 2 =
        (1 + D.re) ^ 2 + D.im ^ 2 + (D.im ^ 2 / (2 * (1 + D.re))) ^ 2 := by
      field_simp [h1a_pos.ne']; ring
    rw [hsq]; linarith [sq_nonneg (D.im ^ 2 / (2 * (1 + D.re)))]
  have hdiff : D.im ^ 2 / (2 * (1 + D.re)) - D.im ^ 2 / 2 ≤ ‖D‖ ^ 3 := by
    have heq : D.im ^ 2 / (2 * (1 + D.re)) - D.im ^ 2 / 2 =
        (-D.re) * D.im ^ 2 / (2 * (1 + D.re)) := by
      field_simp [h1a_pos.ne']; ring
    rw [heq]
    have hden : (1 : ℝ) ≤ 2 * (1 + D.re) := by linarith
    have hnum : (-D.re) * D.im ^ 2 ≤ ‖D‖ ^ 3 := by
      have h1 : -D.re ≤ ‖D‖ := by linarith [neg_abs_le D.re]
      have h2 : D.im ^ 2 ≤ ‖D‖ ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg D.im) hb 2
        simpa [sq_abs] using this
      calc (-D.re) * D.im ^ 2 ≤ ‖D‖ * D.im ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ ≤ ‖D‖ * ‖D‖ ^ 2 := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
        _ = ‖D‖ ^ 3 := by ring
    calc (-D.re) * D.im ^ 2 / (2 * (1 + D.re)) ≤ ‖D‖ ^ 3 / (2 * (1 + D.re)) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ ‖D‖ ^ 3 / 1 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
      _ = ‖D‖ ^ 3 := div_one _
  rw [hnorm]; linarith

lemma norm_cexp_sub_one_le {u : ℂ} (hu : ‖u‖ ≤ 1) : ‖Complex.exp u - 1‖ ≤ 2 * ‖u‖ := by
  have h := Complex.exp_bound hu (n := 1) (by omega)
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    pow_one, Nat.factorial_one] at h
  have h2 : (↑(Nat.succ 1) * (1 * 1 : ℝ)⁻¹) = 2 := by norm_num
  rw [h2] at h; linarith

lemma norm_cexp_sub_quad_le {u : ℂ} (hu : ‖u‖ ≤ 1) :
    ‖Complex.exp u - (1 + u + u ^ 2 / 2)‖ ≤ ‖u‖ ^ 3 := by
  have h := Complex.exp_bound hu (n := 3) (by omega)
  have hsum : ∑ m ∈ Finset.range 3, u ^ m / (m.factorial : ℂ) = 1 + u + u ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at h
  have hc : (↑(Nat.succ 3) : ℝ) / ((Nat.factorial 3 : ℝ) * (3 : ℝ)) ≤ 1 := by
    norm_num [Nat.factorial]
  have hnn : 0 ≤ ‖u‖ ^ 3 := by positivity
  calc ‖Complex.exp u - (1 + u + u ^ 2 / 2)‖
      ≤ ‖u‖ ^ 3 * (↑(Nat.succ 3) / ((Nat.factorial 3 : ℝ) * 3)) := by
        simpa [div_eq_mul_inv] using h
    _ ≤ ‖u‖ ^ 3 * 1 := mul_le_mul_of_nonneg_left hc hnn
    _ = ‖u‖ ^ 3 := mul_one _

lemma real_exp_le_quad {r : ℝ} (hr : |r| ≤ 1) : Real.exp r ≤ 1 + r + r ^ 2 := by
  have h := Real.exp_bound hr (n := 2) (by omega)
  have hsum : ∑ m ∈ Finset.range 2, r ^ m / (m.factorial : ℝ) = 1 + r := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at h
  have hle := (abs_le.mp h).2
  have hc : (↑(Nat.succ 2) : ℝ) / ((Nat.factorial 2 : ℝ) * 2) ≤ 1 := by
    norm_num [Nat.factorial]
  have hsq : |r| ^ 2 = r ^ 2 := sq_abs r
  rw [hsq] at hle
  nlinarith [sq_nonneg r]

lemma real_exp_le_cubic {r : ℝ} (hr : |r| ≤ 1) : Real.exp r ≤ 1 + r + r ^ 2 / 2 + |r| ^ 3 := by
  have h := Real.exp_bound hr (n := 3) (by omega)
  have hsum : ∑ m ∈ Finset.range 3, r ^ m / (m.factorial : ℝ) = 1 + r + r ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at h
  have hle := (abs_le.mp h).2
  have hc : (↑(Nat.succ 3) : ℝ) / ((Nat.factorial 3 : ℝ) * 3) ≤ 1 := by
    norm_num [Nat.factorial]
  nlinarith [pow_nonneg (abs_nonneg r) 3]

/-- Square-root density `u(x) = ∏_i √(1 + b_i x_i)`. -/
def sqrtDensity {I : Type} [Fintype I] (b : I → ℝ) (x : Cube I) : ℝ :=
  ∏ i : I, Real.sqrt (1 + b i * bit i x)

lemma sqrtDensity_sq {I : Type} [Fintype I] {b : I → ℝ} (hb : ∀ i, |b i| ≤ 1) (x : Cube I) :
    (sqrtDensity b x) ^ 2 = prodDensity b x := by
  unfold sqrtDensity prodDensity
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h1 : 0 ≤ 1 + b i * bit i x := by
    have : |b i * bit i x| ≤ 1 := by rw [abs_mul, bit, abs_sgn, mul_one]; exact hb i
    linarith [neg_abs_le (b i * bit i x)]
  exact Real.sq_sqrt h1

lemma sqrtDensity_nonneg {I : Type} [Fintype I] (b : I → ℝ) (x : Cube I) :
    0 ≤ sqrtDensity b x :=
  Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _

lemma walshCoeff_sqrtDensity_sq {I : Type} [Fintype I] {b : I → ℝ}
    (hb : ∀ i, |b i| ≤ 1) (J : Finset I) :
    (walshCoeff (sqrtDensity b) J) ^ 2 =
      ∏ i : I, (if i ∈ J then (1 - coordS b i) / 2 else (1 + coordS b i) / 2) := by
  unfold walshCoeff sqrtDensity walsh
  have hprod : (fun x : Cube I => (∏ i : I, Real.sqrt (1 + b i * bit i x)) * ∏ i ∈ J, bit i x) =
      fun x => ∏ i : I, (Real.sqrt (1 + b i * sgn (x i)) * (if i ∈ J then sgn (x i) else 1)) := by
    ext x
    have hJ : ∏ i ∈ J, bit i x = ∏ i : I, (if i ∈ J then sgn (x i) else 1) := by
      rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]; rfl
    rw [hJ, ← Finset.prod_mul_distrib]; rfl
  rw [hprod, unifAvg_prod_factor_real (fun i c => Real.sqrt (1 + b i * sgn c) * if i ∈ J then sgn c else 1),
    ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h1p : 0 ≤ 1 + b i := by linarith [(abs_le.mp (hb i)).1]
  have h1m : 0 ≤ 1 - b i := by linarith [(abs_le.mp (hb i)).2]
  have hmul : Real.sqrt (1 + b i) * Real.sqrt (1 - b i) = coordS b i := by
    unfold coordS; rw [← Real.sqrt_mul h1p]; congr 1; ring
  by_cases hi : i ∈ J
  · simp only [hi, ↓reduceIte, sgn, mul_one]
    have h0 : ((Real.sqrt (1 + b i) + Real.sqrt (1 + b i * -1) * -1) / 2) ^ 2 =
        ((Real.sqrt (1 + b i)) ^ 2 + (Real.sqrt (1 - b i)) ^ 2 -
          2 * (Real.sqrt (1 + b i) * Real.sqrt (1 - b i))) / 4 := by
      have : 1 + b i * -1 = 1 - b i := by ring
      rw [this]; ring
    simpa [sgn] using (by rw [h0, Real.sq_sqrt h1p, Real.sq_sqrt h1m, hmul]; ring :
      ((Real.sqrt (1 + b i) + Real.sqrt (1 + b i * -1) * -1) / 2) ^ 2 = (1 - coordS b i) / 2)
  · simp only [hi, ↓reduceIte, sgn, mul_one]
    have h0 : ((Real.sqrt (1 + b i) + Real.sqrt (1 + b i * -1)) / 2) ^ 2 =
        ((Real.sqrt (1 + b i)) ^ 2 + (Real.sqrt (1 - b i)) ^ 2 +
          2 * (Real.sqrt (1 + b i) * Real.sqrt (1 - b i))) / 4 := by
      have : 1 + b i * -1 = 1 - b i := by ring
      rw [this]; ring
    simpa [sgn] using (by rw [h0, Real.sq_sqrt h1p, Real.sq_sqrt h1m, hmul]; ring :
      ((Real.sqrt (1 + b i) + Real.sqrt (1 + b i * -1)) / 2) ^ 2 = (1 + coordS b i) / 2)

/-- Spectral multiplier `g(K) u` on the Walsh basis, where `K` has eigenvalues `2 w(J) - S`. -/
def spectralApply {I : Type} [Fintype I] (w b : I → ℝ) (g : ℝ → ℂ) (x : Cube I) : ℂ :=
  ∑ J : Finset I, g (2 * (∑ i ∈ J, w i) - totalS w b) *
    ((walshCoeff (sqrtDensity b) J * walsh J x : ℝ) : ℂ)

/-- Real-valued spectral multiplier `g(K) u` for real `g`. -/
def spectralApplyReal {I : Type} [Fintype I] (w b : I → ℝ) (g : ℝ → ℝ) (x : Cube I) : ℝ :=
  ∑ J : Finset I, g (2 * (∑ i ∈ J, w i) - totalS w b) *
    walshCoeff (sqrtDensity b) J * walsh J x

lemma walshCoeff_spectralApplyReal {I : Type} [Fintype I] (w b : I → ℝ) (g : ℝ → ℝ)
    (J : Finset I) :
    walshCoeff (spectralApplyReal w b g) J =
      g (2 * (∑ i ∈ J, w i) - totalS w b) * walshCoeff (sqrtDensity b) J := by
  unfold walshCoeff spectralApplyReal
  have heq : (fun x : Cube I =>
      (∑ K : Finset I, g (2 * (∑ i ∈ K, w i) - totalS w b) * walshCoeff (sqrtDensity b) K * walsh K x) *
        walsh J x) =
      fun x => ∑ K : Finset I,
        (g (2 * (∑ i ∈ K, w i) - totalS w b) * walshCoeff (sqrtDensity b) K) * (walsh K x * walsh J x) := by
    ext x; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun K _ => by ring
  rw [heq, unifAvg_sum]
  simp only [unifAvg_mul_left, walsh_orthog, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]; rfl

lemma spectralApply_exp_eq_prod {I : Type} [Fintype I] (w b : I → ℝ)
    (ζ : ℂ) (x : Cube I) :
    spectralApply w b (fun k => Complex.exp (ζ * (k : ℂ))) x =
      ∏ i : I, Complex.exp (ζ * (w i * coordS b i : ℝ)) *
        (Complex.cosh (ζ * (w i : ℝ)) * (Real.sqrt (1 + b i * bit i x) : ℂ) -
         Complex.sinh (ζ * (w i : ℝ)) * (Real.sqrt (1 - b i * bit i x) : ℂ)) := by
  -- Expand both sides in the Walsh basis
  have h1 : ∀ i : I,
      let z : ℂ := ζ * (w i : ℝ)
      let c0 : ℝ := (Real.sqrt (1 + b i) + Real.sqrt (1 - b i)) / 2
      let c1 : ℝ := (Real.sqrt (1 + b i) - Real.sqrt (1 - b i)) / 2
      Complex.exp (z * (coordS b i : ℝ)) *
        (Complex.cosh z * (Real.sqrt (1 + b i * bit i x) : ℂ) -
         Complex.sinh z * (Real.sqrt (1 - b i * bit i x) : ℂ)) =
      Complex.exp (z * (coordS b i - 1 : ℝ)) * (c0 : ℂ) +
      Complex.exp (z * (coordS b i + 1 : ℝ)) * (c1 : ℂ) * (bit i x : ℂ) := by
    intro i z c0 c1
    have hu : (Real.sqrt (1 + b i * bit i x) : ℂ) = (c0 : ℂ) + (c1 : ℂ) * (bit i x : ℂ) := by
      have hreal : Real.sqrt (1 + b i * bit i x) = c0 + c1 * bit i x := by
        cases hx : x i <;> simp [bit, sgn, c0, c1, hx] <;> ring
      exact_mod_cast hreal
    have huf : (Real.sqrt (1 - b i * bit i x) : ℂ) = (c0 : ℂ) - (c1 : ℂ) * (bit i x : ℂ) := by
      have hreal : Real.sqrt (1 - b i * bit i x) = c0 - c1 * bit i x := by
        cases hx : x i <;> simp [bit, sgn, c0, c1, hx] <;> ring
      exact_mod_cast hreal
    rw [hu, huf]
    have hcm : Complex.cosh z - Complex.sinh z = Complex.exp (-z) := by
      unfold Complex.cosh Complex.sinh; ring
    have hcp : Complex.cosh z + Complex.sinh z = Complex.exp z := by
      unfold Complex.cosh Complex.sinh; ring
    calc Complex.exp (z * (coordS b i : ℝ)) *
          (Complex.cosh z * ((c0 : ℂ) + (c1 : ℂ) * (bit i x : ℂ)) -
           Complex.sinh z * ((c0 : ℂ) - (c1 : ℂ) * (bit i x : ℂ)))
        = Complex.exp (z * (coordS b i : ℝ)) * (Complex.cosh z - Complex.sinh z) * (c0 : ℂ) +
          Complex.exp (z * (coordS b i : ℝ)) * (Complex.cosh z + Complex.sinh z) * (c1 : ℂ) * (bit i x : ℂ) := by
            ring
      _ = Complex.exp (z * (coordS b i : ℝ)) * Complex.exp (-z) * (c0 : ℂ) +
          Complex.exp (z * (coordS b i : ℝ)) * Complex.exp z * (c1 : ℂ) * (bit i x : ℂ) := by
            rw [hcm, hcp]
      _ = Complex.exp (z * (coordS b i - 1 : ℝ)) * (c0 : ℂ) +
          Complex.exp (z * (coordS b i + 1 : ℝ)) * (c1 : ℂ) * (bit i x : ℂ) := by
            rw [← Complex.exp_add, ← Complex.exp_add]
            congr 3 <;> push_cast <;> ring
  have hprod_eq : ∏ i : I, Complex.exp (ζ * (w i * coordS b i : ℝ)) *
        (Complex.cosh (ζ * (w i : ℝ)) * (Real.sqrt (1 + b i * bit i x) : ℂ) -
         Complex.sinh (ζ * (w i : ℝ)) * (Real.sqrt (1 - b i * bit i x) : ℂ)) =
      ∏ i : I, (Complex.exp (ζ * (w i * (coordS b i + 1) : ℝ)) *
          (((Real.sqrt (1 + b i) - Real.sqrt (1 - b i)) / 2 : ℝ) : ℂ) * (bit i x : ℂ) +
        Complex.exp (ζ * (w i * (coordS b i - 1) : ℝ)) *
          (((Real.sqrt (1 + b i) + Real.sqrt (1 - b i)) / 2 : ℝ) : ℂ)) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    have hi := h1 i
    dsimp only at hi
    have hmul1 : ζ * (w i : ℝ) * (coordS b i : ℝ) = ζ * (w i * coordS b i : ℝ) := by push_cast; ring
    have hmul2 : ζ * (w i : ℝ) * (coordS b i - 1 : ℝ) = ζ * (w i * (coordS b i - 1) : ℝ) := by push_cast; ring
    have hmul3 : ζ * (w i : ℝ) * (coordS b i + 1 : ℝ) = ζ * (w i * (coordS b i + 1) : ℝ) := by push_cast; ring
    rw [hmul1, hmul2, hmul3] at hi
    rw [hi, add_comm]
  rw [hprod_eq, Fintype.prod_add]
  unfold spectralApply
  refine Finset.sum_congr rfl fun J _ => ?_
  have hcoeff : (walshCoeff (sqrtDensity b) J : ℂ) =
      (∏ i ∈ J, (((Real.sqrt (1 + b i) - Real.sqrt (1 - b i)) / 2 : ℝ) : ℂ)) *
      (∏ i ∈ Jᶜ, (((Real.sqrt (1 + b i) + Real.sqrt (1 - b i)) / 2 : ℝ) : ℂ)) := by
    have hreal : walshCoeff (sqrtDensity b) J =
        (∏ i ∈ J, (Real.sqrt (1 + b i) - Real.sqrt (1 - b i)) / 2) *
        (∏ i ∈ Jᶜ, (Real.sqrt (1 + b i) + Real.sqrt (1 - b i)) / 2) := by
      unfold walshCoeff sqrtDensity walsh
      have hpr : (fun y : Cube I => (∏ i : I, Real.sqrt (1 + b i * bit i y)) * ∏ i ∈ J, bit i y) =
          fun y => ∏ i : I, (Real.sqrt (1 + b i * sgn (y i)) * (if i ∈ J then sgn (y i) else 1)) := by
        ext y
        have hJ : ∏ i ∈ J, bit i y = ∏ i : I, (if i ∈ J then sgn (y i) else 1) := by
          rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]; rfl
        rw [hJ, ← Finset.prod_mul_distrib]; rfl
      rw [hpr, unifAvg_prod_factor_real (fun i c => Real.sqrt (1 + b i * sgn c) * if i ∈ J then sgn c else 1),
        ← Finset.prod_mul_prod_compl J]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => by
          simp [hi, sgn, ← sub_eq_add_neg]
      · refine Finset.prod_congr rfl fun i hi => by
          have hni : i ∉ J := Finset.mem_compl.mp hi
          simp [hni, sgn, ← sub_eq_add_neg]
    rw [hreal, Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_prod]
  have hwalshC : (walsh J x : ℂ) = ∏ i ∈ J, (bit i x : ℂ) := by
    unfold walsh; exact Complex.ofReal_prod _ _
  have hexp_split :
      (∏ i ∈ Jᶜ, Complex.exp (ζ * (w i * (coordS b i - 1) : ℝ))) *
      (∏ i ∈ J, Complex.exp (ζ * (w i * (coordS b i + 1) : ℝ))) =
      Complex.exp (ζ * ((2 * (∑ i ∈ J, w i) - totalS w b : ℝ) : ℂ)) := by
    rw [← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
    congr 1
    have hsum_real : (∑ i ∈ Jᶜ, w i * (coordS b i - 1)) + ∑ i ∈ J, w i * (coordS b i + 1) =
        2 * (∑ i ∈ J, w i) - totalS w b := by
      have h1 : ∑ i ∈ Jᶜ, w i * (coordS b i - 1) =
          (∑ i ∈ Jᶜ, w i * coordS b i) - ∑ i ∈ Jᶜ, w i := by
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
      have h2 : ∑ i ∈ J, w i * (coordS b i + 1) =
          (∑ i ∈ J, w i * coordS b i) + ∑ i ∈ J, w i := by
        simp_rw [mul_add, mul_one, Finset.sum_add_distrib]
      have hR : (∑ i ∈ Jᶜ, w i * coordS b i) + ∑ i ∈ J, w i * coordS b i = totalR w b := by
        rw [Finset.sum_compl_add_sum]; rfl
      have hW : (∑ i ∈ Jᶜ, w i) + ∑ i ∈ J, w i = totalW w := by
        rw [Finset.sum_compl_add_sum]; rfl
      rw [h1, h2]; unfold totalS; linarith
    exact_mod_cast hsum_real
  rw [Complex.ofReal_mul, hcoeff, hwalshC]
  simp_rw [Finset.prod_mul_distrib]
  rw [← hexp_split]; ring

set_option maxHeartbeats 400000 in
/-- Single-coordinate `L₁`-weighted bound on `u_i |e^{z A_i} u_i|`. -/
private lemma single_coord_smooth_bound {b s : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1)
    (hs : s = Real.sqrt (1 - b ^ 2)) {z : ℂ} (hz : ‖z‖ ≤ s / 24) :
    ((1 + b) * ‖Complex.exp (z * (s : ℝ)) *
        (Complex.cosh z - Complex.sinh z * ((1 - b) / s : ℝ))‖ +
     (1 - b) * ‖Complex.exp (z * (s : ℝ)) *
        (Complex.cosh z - Complex.sinh z * ((1 + b) / s : ℝ))‖) / 2 ≤
      Real.exp (b ^ 2 * z.re ^ 2 / 2 + 54 * (b ^ 2 / s) * ‖z‖ ^ 3) := by
  have hs_pos : 0 < s := by rw [hs]; exact Real.sqrt_pos.mpr (by nlinarith)
  have hs_le : s ≤ 1 := by
    rw [hs]; exact Real.sqrt_le_one.mpr (by nlinarith)
  have hs_sq : s ^ 2 = 1 - b ^ 2 := by rw [hs]; exact Real.sq_sqrt (by nlinarith)
  have hz_le : ‖z‖ ≤ 1 / 24 := le_trans hz (div_le_div_of_nonneg_right hs_le (by norm_num))
  -- Define D(σ) for σ ∈ {+1, -1}
  let Dp : ℂ := Complex.exp (z * (s : ℝ)) * (Complex.cosh z - Complex.sinh z * ((1 - b) / s : ℝ)) - 1
  let Dm : ℂ := Complex.exp (z * (s : ℝ)) * (Complex.cosh z - Complex.sinh z * ((1 + b) / s : ℝ)) - 1
  let p : ℝ := (1 - s) / 2
  let q : ℝ := (1 + s) / 2
  let lp : ℝ := 1 + s
  let lm : ℝ := -(1 - s)
  have hp0 : 0 ≤ p := by dsimp only [p]; linarith
  have hq0 : 0 ≤ q := by dsimp only [q]; linarith
  have hpq : p + q = 1 := by dsimp only [p, q]; ring
  have hmean_l : p * lp + q * lm = 0 := by dsimp only [p, q, lp, lm]; ring
  have hvar_l : p * lp ^ 2 + q * lm ^ 2 = b ^ 2 := by
    dsimp only [p, q, lp, lm]; nlinarith [hs_sq]
  have hcub_l : p * |lp| ^ 3 + q * |lm| ^ 3 ≤ 2 * b ^ 2 := by
    have hlp : |lp| = 1 + s := abs_of_pos (by dsimp only [lp]; linarith)
    have hlm : |lm| = 1 - s := by dsimp only [lm]; rw [abs_neg, abs_of_nonneg (by linarith)]
    rw [hlp, hlm]; dsimp only [p, q]
    have : (1 - s) / 2 * (1 + s) ^ 3 + (1 + s) / 2 * (1 - s) ^ 3 = (1 - s ^ 2) * (1 + s ^ 2) := by ring
    rw [this, hs_sq]
    have h1 : 1 - (1 - b ^ 2) = b ^ 2 := by ring
    rw [h1]
    have h2 : 1 + (1 - b ^ 2) ≤ 2 := by nlinarith
    nlinarith [sq_nonneg b]
  -- Spectral representation of 1 + Dp and 1 + Dm
  have hspec_mean : ((1 + b : ℂ) * Dp + (1 - b : ℂ) * Dm) / 2 =
      (p : ℂ) * (Complex.exp (z * (lp : ℝ)) - 1) + (q : ℂ) * (Complex.exp (z * (lm : ℝ)) - 1) := by
    dsimp only [Dp, Dm, p, q, lp, lm]
    unfold Complex.cosh Complex.sinh
    have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
    have hsqC : (1 - (b : ℂ) ^ 2) = (s : ℂ) ^ 2 := by exact_mod_cast hs_sq.symm
    have hexp1 : Complex.exp (z * ((1 + s : ℝ) : ℂ)) = Complex.exp (z * (s : ℝ)) * Complex.exp z := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hexp2 : Complex.exp (z * ((-(1 - s) : ℝ) : ℂ)) = Complex.exp (z * (s : ℝ)) * Complex.exp (-z) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp1, hexp2]
    have hmid : ((1 + (b : ℂ)) * (Complex.exp (z * (s : ℝ)) *
          ((Complex.exp z + Complex.exp (-z)) / 2 - (Complex.exp z - Complex.exp (-z)) / 2 *
            (((1 - b) / s : ℝ) : ℂ)) - 1) +
        (1 - (b : ℂ)) * (Complex.exp (z * (s : ℝ)) *
          ((Complex.exp z + Complex.exp (-z)) / 2 - (Complex.exp z - Complex.exp (-z)) / 2 *
            (((1 + b) / s : ℝ) : ℂ)) - 1)) / 2 =
        Complex.exp (z * (s : ℝ)) *
          ((Complex.exp z + Complex.exp (-z)) / 2 -
            (Complex.exp z - Complex.exp (-z)) / 2 * ((1 - (b : ℂ) ^ 2) / (s : ℂ))) - 1 := by
      push_cast; ring
    rw [hmid, hsqC]
    push_cast
    field_simp [hsC]
    ring
  -- Norm bound on Dp and Dm
  have hnorm_D : ∀ ε : ℝ, |ε| = 1 →
      ‖Complex.exp (z * (s : ℝ)) * (Complex.cosh z - Complex.sinh z * ((1 - b * ε) / s : ℝ)) - 1‖ ≤
        12 * ‖z‖ / s := by
    intro ε hε
    have hsplit : Complex.exp (z * (s : ℝ)) * (Complex.cosh z - Complex.sinh z * ((1 - b * ε) / s : ℝ)) - 1 =
        ((p : ℂ) * (Complex.exp (z * (lp : ℝ)) - 1) + (q : ℂ) * (Complex.exp (z * (lm : ℝ)) - 1)) +
        (((b * (ε - b) / s : ℝ) : ℂ) * Complex.exp (z * (s : ℝ)) * Complex.sinh z) := by
      dsimp only [p, q, lp, lm]
      unfold Complex.cosh Complex.sinh
      have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
      have hsqC : (s : ℂ) ^ 2 = 1 - (b : ℂ) ^ 2 := by exact_mod_cast hs_sq
      have hexp1 : Complex.exp (z * ((1 + s : ℝ) : ℂ)) = Complex.exp (z * (s : ℝ)) * Complex.exp z := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hexp2 : Complex.exp (z * ((-(1 - s) : ℝ) : ℂ)) = Complex.exp (z * (s : ℝ)) * Complex.exp (-z) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp1, hexp2]; push_cast
      field_simp [hsC]
      linear_combination (Complex.exp (z * ↑s) * (Complex.exp z - Complex.exp (-z))) * hsqC
    rw [hsplit]
    have hlp_le : ‖z * (lp : ℝ)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by dsimp only [lp]; linarith)]
      dsimp only [lp]; nlinarith [norm_nonneg z]
    have hlm_le : ‖z * (lm : ℝ)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have : |lm| ≤ 1 := by dsimp only [lm]; rw [abs_neg, abs_of_nonneg (by linarith)]; linarith
      nlinarith [norm_nonneg z]
    have ht1 : ‖(p : ℂ) * (Complex.exp (z * (lp : ℝ)) - 1) + (q : ℂ) * (Complex.exp (z * (lm : ℝ)) - 1)‖ ≤
        4 * ‖z‖ := by
      calc _ ≤ ‖(p : ℂ) * (Complex.exp (z * (lp : ℝ)) - 1)‖ +
               ‖(q : ℂ) * (Complex.exp (z * (lm : ℝ)) - 1)‖ := norm_add_le _ _
        _ ≤ p * (2 * ‖z * (lp : ℝ)‖) + q * (2 * ‖z * (lm : ℝ)‖) := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg hp0, Real.norm_of_nonneg hq0]
            exact add_le_add (mul_le_mul_of_nonneg_left (norm_cexp_sub_one_le hlp_le) hp0)
              (mul_le_mul_of_nonneg_left (norm_cexp_sub_one_le hlm_le) hq0)
        _ ≤ p * (4 * ‖z‖) + q * (4 * ‖z‖) := by
            have h1 : ‖z * (lp : ℝ)‖ ≤ 2 * ‖z‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by dsimp only [lp]; linarith)]
              dsimp only [lp]; nlinarith [norm_nonneg z]
            have h2 : ‖z * (lm : ℝ)‖ ≤ 2 * ‖z‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              have : |lm| ≤ 2 := by dsimp only [lm]; rw [abs_neg, abs_of_nonneg (by linarith)]; linarith
              nlinarith [norm_nonneg z]
            nlinarith
        _ = 4 * ‖z‖ := by rw [← add_mul, hpq, one_mul]
    have ht2 : ‖(((b * (ε - b) / s : ℝ) : ℂ) * Complex.exp (z * (s : ℝ)) * Complex.sinh z)‖ ≤
        8 * ‖z‖ / s := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hfac : |b * (ε - b) / s| ≤ 2 / s := by
        rw [abs_div, abs_of_pos hs_pos]
        refine div_le_div_of_nonneg_right ?_ hs_pos.le
        rw [abs_mul, abs_of_nonneg hb0]
        have hεb : |ε - b| ≤ 2 := by
          calc |ε - b| ≤ |ε| + |b| := abs_sub _ _
            _ = 1 + b := by rw [hε, abs_of_nonneg hb0]
            _ ≤ 2 := by linarith
        nlinarith
      have hexp_le : ‖Complex.exp (z * (s : ℝ))‖ ≤ 2 := by
        rw [Complex.norm_exp]
        have hre : (z * (s : ℝ)).re ≤ 1 / 2 := by
          simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
          have := (abs_le.mp (Complex.abs_re_le_norm z)).2
          nlinarith
        exact le_trans (Real.exp_le_exp.mpr hre) (by linarith [real_exp_le_quad (r := 1 / 2) (by norm_num)])
      have hsinh_le : ‖Complex.sinh z‖ ≤ 2 * ‖z‖ := by
        unfold Complex.sinh
        have h1 : Complex.exp z - Complex.exp (-z) = (Complex.exp z - 1) - (Complex.exp (-z) - 1) := by ring
        rw [h1, norm_div, Complex.norm_two]
        have h2 := norm_cexp_sub_one_le (u := z) (by linarith)
        have h3 := norm_cexp_sub_one_le (u := -z) (by rw [norm_neg]; linarith)
        rw [norm_neg] at h3
        have h4 : ‖(Complex.exp z - 1) - (Complex.exp (-z) - 1)‖ ≤ 4 * ‖z‖ :=
          le_trans (norm_sub_le _ _) (by linarith)
        linarith
      calc |b * (ε - b) / s| * ‖Complex.exp (z * (s : ℝ))‖ * ‖Complex.sinh z‖
          ≤ (2 / s) * 2 * (2 * ‖z‖) := by
            exact mul_le_mul (mul_le_mul hfac hexp_le (norm_nonneg _) (by positivity))
              hsinh_le (norm_nonneg _) (by positivity)
        _ = 8 * ‖z‖ / s := by ring
    have ht1' : 4 * ‖z‖ ≤ 4 * ‖z‖ / s := by
      rw [le_div_iff₀ hs_pos]; nlinarith [norm_nonneg z]
    calc _ ≤ 4 * ‖z‖ + 8 * ‖z‖ / s := le_trans (norm_add_le _ _) (add_le_add ht1 ht2)
      _ ≤ 4 * ‖z‖ / s + 8 * ‖z‖ / s := add_le_add_left ht1' _
      _ = 12 * ‖z‖ / s := by ring
  have hDp_norm : ‖Dp‖ ≤ 12 * ‖z‖ / s := by simpa [Dp] using hnorm_D 1 (by norm_num)
  have hDm_norm : ‖Dm‖ ≤ 12 * ‖z‖ / s := by
    have h := hnorm_D (-1) (by norm_num)
    simpa [Dm, mul_neg_one, sub_neg_eq_add] using h
  have hDp_half : ‖Dp‖ ≤ 1 / 2 := le_trans hDp_norm (by rw [div_le_iff₀ hs_pos]; linarith)
  have hDm_half : ‖Dm‖ ≤ 1 / 2 := le_trans hDm_norm (by rw [div_le_iff₀ hs_pos]; linarith)
  -- Bound E_μ[Re D]
  have hRe_bound : ((1 + b) * Dp.re + (1 - b) * Dm.re) / 2 ≤
      b ^ 2 * (z.re ^ 2 - z.im ^ 2) / 2 + 2 * b ^ 2 * ‖z‖ ^ 3 := by
    have hre_eq : ((1 + b) * Dp.re + (1 - b) * Dm.re) / 2 =
        (((1 + b : ℂ) * Dp + (1 - b : ℂ) * Dm) / 2).re := by
      simp [Complex.add_re, Complex.mul_re]
    rw [hre_eq, hspec_mean]
    have hdiff : ((p : ℂ) * (Complex.exp (z * (lp : ℝ)) - 1) +
        (q : ℂ) * (Complex.exp (z * (lm : ℝ)) - 1)) - ((b ^ 2 / 2 : ℝ) : ℂ) * z ^ 2 =
        (p : ℂ) * (Complex.exp (z * (lp : ℝ)) - (1 + z * (lp : ℝ) + (z * (lp : ℝ)) ^ 2 / 2)) +
        (q : ℂ) * (Complex.exp (z * (lm : ℝ)) - (1 + z * (lm : ℝ) + (z * (lm : ℝ)) ^ 2 / 2)) := by
      have hmC : (p : ℂ) * (lp : ℝ) + (q : ℂ) * (lm : ℝ) = 0 := by exact_mod_cast hmean_l
      have hvC : (p : ℂ) * (lp : ℝ) ^ 2 + (q : ℂ) * (lm : ℝ) ^ 2 = (b ^ 2 : ℝ) := by
        exact_mod_cast hvar_l
      push_cast at hmC hvC ⊢
      linear_combination z * hmC + (z ^ 2 / 2) * hvC
    have hlp_le : ‖z * (lp : ℝ)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by dsimp only [lp]; linarith)]
      have hlp2 : lp ≤ 2 := by dsimp only [lp]; linarith
      calc ‖z‖ * lp ≤ (1 / 24) * 2 := mul_le_mul hz_le hlp2 (by dsimp only [lp]; linarith) (by norm_num)
        _ ≤ 1 := by norm_num
    have hlm_le : ‖z * (lm : ℝ)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hlm1 : |lm| ≤ 1 := by dsimp only [lm]; rw [abs_neg, abs_of_nonneg (by linarith)]; linarith
      calc ‖z‖ * |lm| ≤ (1 / 24) * 1 := mul_le_mul hz_le hlm1 (abs_nonneg _) (by norm_num)
        _ ≤ 1 := by norm_num
    have hnorm_diff : ‖((p : ℂ) * (Complex.exp (z * (lp : ℝ)) - 1) +
        (q : ℂ) * (Complex.exp (z * (lm : ℝ)) - 1)) - ((b ^ 2 / 2 : ℝ) : ℂ) * z ^ 2‖ ≤
        2 * b ^ 2 * ‖z‖ ^ 3 := by
      rw [hdiff]
      have ht1 : ‖(p : ℂ) * (Complex.exp (z * (lp : ℝ)) - (1 + z * (lp : ℝ) + (z * (lp : ℝ)) ^ 2 / 2))‖ ≤
          p * ‖z * (lp : ℝ)‖ ^ 3 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp0]
        exact mul_le_mul_of_nonneg_left (norm_cexp_sub_quad_le hlp_le) hp0
      have ht2 : ‖(q : ℂ) * (Complex.exp (z * (lm : ℝ)) - (1 + z * (lm : ℝ) + (z * (lm : ℝ)) ^ 2 / 2))‖ ≤
          q * ‖z * (lm : ℝ)‖ ^ 3 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq0]
        exact mul_le_mul_of_nonneg_left (norm_cexp_sub_quad_le hlm_le) hq0
      have h3 : p * ‖z * (lp : ℝ)‖ ^ 3 + q * ‖z * (lm : ℝ)‖ ^ 3 =
          (p * |lp| ^ 3 + q * |lm| ^ 3) * ‖z‖ ^ 3 := by
        simp_rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]; ring
      exact (norm_add_le _ _).trans ((add_le_add ht1 ht2).trans
        (h3.le.trans (mul_le_mul_of_nonneg_right hcub_l (by positivity))))
    have hre_diff := (abs_le.mp (le_trans (Complex.abs_re_le_norm _) hnorm_diff)).2
    have hquad_re : (((b ^ 2 / 2 : ℝ) : ℂ) * z ^ 2).re = b ^ 2 * (z.re ^ 2 - z.im ^ 2) / 2 := by
      simp [sq, Complex.mul_re]; ring
    rw [Complex.sub_re, hquad_re] at hre_diff
    linarith
  -- Bound E_μ[(Im D)²] and E_μ[‖D‖²] via 1-bit Parseval
  have hparseval_sq : ∀ (α β : ℝ),
      let w0 := (Real.sqrt (1 + b) + Real.sqrt (1 - b)) / 2
      let w1 := (Real.sqrt (1 + b) - Real.sqrt (1 - b)) / 2
      ((1 + b) * ((Real.sqrt (1 + b))⁻¹ * (w0 * α + w1 * β)) ^ 2 +
       (1 - b) * ((Real.sqrt (1 - b))⁻¹ * (w0 * α - w1 * β)) ^ 2) / 2 =
      q * α ^ 2 + p * β ^ 2 := by
    intro α β w0 w1
    have h1p : 0 < 1 + b := by linarith
    have h1m : 0 < 1 - b := by linarith
    have hw0_sq : w0 ^ 2 = q := by
      dsimp only [w0, q]
      have hmul : Real.sqrt (1 + b) * Real.sqrt (1 - b) = s := by
        rw [hs, ← Real.sqrt_mul h1p.le]; congr 1; ring
      have : ((Real.sqrt (1 + b) + Real.sqrt (1 - b)) / 2) ^ 2 =
          ((Real.sqrt (1 + b)) ^ 2 + (Real.sqrt (1 - b)) ^ 2 +
            2 * (Real.sqrt (1 + b) * Real.sqrt (1 - b))) / 4 := by ring
      rw [this, Real.sq_sqrt h1p.le, Real.sq_sqrt h1m.le, hmul]; ring
    have hw1_sq : w1 ^ 2 = p := by
      dsimp only [w1, p]
      have hmul : Real.sqrt (1 + b) * Real.sqrt (1 - b) = s := by
        rw [hs, ← Real.sqrt_mul h1p.le]; congr 1; ring
      have : ((Real.sqrt (1 + b) - Real.sqrt (1 - b)) / 2) ^ 2 =
          ((Real.sqrt (1 + b)) ^ 2 + (Real.sqrt (1 - b)) ^ 2 -
            2 * (Real.sqrt (1 + b) * Real.sqrt (1 - b))) / 4 := by ring
      rw [this, Real.sq_sqrt h1p.le, Real.sq_sqrt h1m.le, hmul]; ring
    rw [mul_pow, mul_pow, inv_pow, inv_pow, Real.sq_sqrt h1p.le, Real.sq_sqrt h1m.le,
      ← mul_assoc, mul_inv_cancel₀ h1p.ne', one_mul,
      ← mul_assoc, mul_inv_cancel₀ h1m.ne', one_mul]
    rw [← hw0_sq, ← hw1_sq]; ring
  -- Express Dp and Dm in the (w0, w1) basis
  have h1p : 0 < 1 + b := by linarith
  have h1m : 0 < 1 - b := by linarith
  let w0 : ℝ := (Real.sqrt (1 + b) + Real.sqrt (1 - b)) / 2
  let w1 : ℝ := (Real.sqrt (1 + b) - Real.sqrt (1 - b)) / 2
  have hDp_basis : Dp = ((Real.sqrt (1 + b))⁻¹ : ℂ) *
      ((w0 : ℂ) * (Complex.exp (z * (lm : ℝ)) - 1) + (w1 : ℂ) * (Complex.exp (z * (lp : ℝ)) - 1)) := by
    have hsp : Real.sqrt (1 + b) * Real.sqrt (1 - b) = s := by
      rw [hs, ← Real.sqrt_mul h1p.le]; congr 1; ring
    have hratio : Real.sqrt (1 - b) / Real.sqrt (1 + b) = (1 - b) / s := by
      rw [← hsp]
      have hne : Real.sqrt (1 + b) ≠ 0 := (Real.sqrt_pos.mpr h1p).ne'
      have hne2 : Real.sqrt (1 - b) ≠ 0 := (Real.sqrt_pos.mpr h1m).ne'
      have hsq : Real.sqrt (1 - b) * Real.sqrt (1 - b) = 1 - b := Real.mul_self_sqrt h1m.le
      field_simp [hne, hne2]; linarith
    have h1 : (w0 : ℂ) + (w1 : ℂ) = (Real.sqrt (1 + b) : ℂ) := by
      dsimp only [w0, w1]; push_cast; ring
    have h2 : (w0 : ℂ) - (w1 : ℂ) = (Real.sqrt (1 - b) : ℂ) := by
      dsimp only [w0, w1]; push_cast; ring
    have hneC : (Real.sqrt (1 + b) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h1p).ne'
    have hratioC : (Real.sqrt (1 - b) : ℂ) / (Real.sqrt (1 + b) : ℂ) = (((1 - b) / s : ℝ) : ℂ) := by
      exact_mod_cast hratio
    dsimp only [Dp, lp, lm]
    unfold Complex.cosh Complex.sinh
    have hexp1 : Complex.exp (z * ((1 + s : ℝ) : ℂ)) = Complex.exp (z * (s : ℝ)) * Complex.exp z := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hexp2 : Complex.exp (z * ((-(1 - s) : ℝ) : ℂ)) = Complex.exp (z * (s : ℝ)) * Complex.exp (-z) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp1, hexp2, ← hratioC]
    have hlin : (w0 : ℂ) * (Complex.exp (z * (s : ℝ)) * Complex.exp (-z) - 1) +
        (w1 : ℂ) * (Complex.exp (z * (s : ℝ)) * Complex.exp z - 1) =
        Complex.exp (z * (s : ℝ)) * ((Complex.exp z + Complex.exp (-z)) / 2 * ((w0 : ℂ) + (w1 : ℂ)) -
          (Complex.exp z - Complex.exp (-z)) / 2 * ((w0 : ℂ) - (w1 : ℂ))) - ((w0 : ℂ) + (w1 : ℂ)) := by ring
    rw [hlin, h1, h2]
    field_simp [hneC]
  have hDm_basis : Dm = ((Real.sqrt (1 - b))⁻¹ : ℂ) *
      ((w0 : ℂ) * (Complex.exp (z * (lm : ℝ)) - 1) - (w1 : ℂ) * (Complex.exp (z * (lp : ℝ)) - 1)) := by
    have hsp : Real.sqrt (1 + b) * Real.sqrt (1 - b) = s := by
      rw [hs, ← Real.sqrt_mul h1p.le]; congr 1; ring
    have hratio : Real.sqrt (1 + b) / Real.sqrt (1 - b) = (1 + b) / s := by
      rw [← hsp]
      have hne : Real.sqrt (1 + b) ≠ 0 := (Real.sqrt_pos.mpr h1p).ne'
      have hne2 : Real.sqrt (1 - b) ≠ 0 := (Real.sqrt_pos.mpr h1m).ne'
      have hsq : Real.sqrt (1 + b) * Real.sqrt (1 + b) = 1 + b := Real.mul_self_sqrt h1p.le
      field_simp [hne, hne2]; linarith
    have h1 : (w0 : ℂ) + (w1 : ℂ) = (Real.sqrt (1 + b) : ℂ) := by
      dsimp only [w0, w1]; push_cast; ring
    have h2 : (w0 : ℂ) - (w1 : ℂ) = (Real.sqrt (1 - b) : ℂ) := by
      dsimp only [w0, w1]; push_cast; ring
    have hneC : (Real.sqrt (1 - b) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h1m).ne'
    have hratioC : (Real.sqrt (1 + b) : ℂ) / (Real.sqrt (1 - b) : ℂ) = (((1 + b) / s : ℝ) : ℂ) := by
      exact_mod_cast hratio
    dsimp only [Dm, lp, lm]
    unfold Complex.cosh Complex.sinh
    have hexp1 : Complex.exp (z * ((1 + s : ℝ) : ℂ)) = Complex.exp (z * (s : ℝ)) * Complex.exp z := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hexp2 : Complex.exp (z * ((-(1 - s) : ℝ) : ℂ)) = Complex.exp (z * (s : ℝ)) * Complex.exp (-z) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp1, hexp2, ← hratioC]
    have hlin : (w0 : ℂ) * (Complex.exp (z * (s : ℝ)) * Complex.exp (-z) - 1) -
        (w1 : ℂ) * (Complex.exp (z * (s : ℝ)) * Complex.exp z - 1) =
        Complex.exp (z * (s : ℝ)) * ((Complex.exp z + Complex.exp (-z)) / 2 * ((w0 : ℂ) - (w1 : ℂ)) -
          (Complex.exp z - Complex.exp (-z)) / 2 * ((w0 : ℂ) + (w1 : ℂ))) - ((w0 : ℂ) - (w1 : ℂ)) := by ring
    rw [hlin, h1, h2]
    field_simp [hneC]
  -- Bound E_μ[(Im D)²]
  have hIm_bound : ((1 + b) * Dp.im ^ 2 + (1 - b) * Dm.im ^ 2) / 2 ≤
      b ^ 2 * z.im ^ 2 + 8 * b ^ 2 * ‖z‖ ^ 3 := by
    have hDp_im : Dp.im = (Real.sqrt (1 + b))⁻¹ *
        (w0 * (Complex.exp (z * (lm : ℝ)) - 1).im + w1 * (Complex.exp (z * (lp : ℝ)) - 1).im) := by
      rw [hDp_basis]; simp [Complex.mul_im]
    have hDm_im : Dm.im = (Real.sqrt (1 - b))⁻¹ *
        (w0 * (Complex.exp (z * (lm : ℝ)) - 1).im - w1 * (Complex.exp (z * (lp : ℝ)) - 1).im) := by
      rw [hDm_basis]; simp [Complex.mul_im]
    rw [hDp_im, hDm_im, hparseval_sq]
    have him_le : ∀ l : ℝ, |l| ≤ 2 →
        (Complex.exp (z * (l : ℝ)) - 1).im ^ 2 ≤ (1 + 8 * ‖z‖) * l ^ 2 * z.im ^ 2 := by
      intro l hl
      have heq : (Complex.exp (z * (l : ℝ)) - 1).im = Real.exp (z.re * l) * Real.sin (z.im * l) := by
        simp [Complex.exp_im]
      rw [heq, mul_pow]
      have hsin : (Real.sin (z.im * l)) ^ 2 ≤ (z.im * l) ^ 2 := by
        rw [← sq_abs (Real.sin (z.im * l)), ← sq_abs (z.im * l)]
        exact pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs) 2
      have hexp : (Real.exp (z.re * l)) ^ 2 ≤ 1 + 8 * ‖z‖ := by
        rw [← Real.exp_nat_mul]
        simp only [Nat.cast_ofNat]
        have hre_abs : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
        have hmul_abs : |z.re * l| ≤ 2 * ‖z‖ := by
          rw [abs_mul]
          calc |z.re| * |l| ≤ ‖z‖ * 2 := mul_le_mul hre_abs hl (abs_nonneg l) (norm_nonneg z)
            _ = 2 * ‖z‖ := by ring
        have h2mul : |2 * (z.re * l)| ≤ 4 * ‖z‖ := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
        have hr : |2 * (z.re * l)| ≤ 1 := by linarith
        have hq := real_exp_le_quad hr
        have h1 : 2 * (z.re * l) ≤ 4 * ‖z‖ := le_trans (le_abs_self _) h2mul
        have h2 : (2 * (z.re * l)) ^ 2 ≤ 4 * ‖z‖ := by
          have hsq : (2 * (z.re * l)) ^ 2 ≤ (4 * ‖z‖) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2mul 2
          have h41 : 4 * ‖z‖ ≤ 1 := by linarith
          calc (2 * (z.re * l)) ^ 2 ≤ (4 * ‖z‖) ^ 2 := hsq
            _ = (4 * ‖z‖) * (4 * ‖z‖) := sq _
            _ ≤ (4 * ‖z‖) * 1 := mul_le_mul_of_nonneg_left h41 (by positivity)
            _ = 4 * ‖z‖ := mul_one _
        linarith
      calc (Real.exp (z.re * l)) ^ 2 * (Real.sin (z.im * l)) ^ 2
          ≤ (1 + 8 * ‖z‖) * (z.im * l) ^ 2 :=
            mul_le_mul hexp hsin (sq_nonneg _) (by positivity)
        _ = (1 + 8 * ‖z‖) * l ^ 2 * z.im ^ 2 := by ring
    have hlm2 : |lm| ≤ 2 := by dsimp only [lm]; rw [abs_neg, abs_of_nonneg (by linarith)]; linarith
    have hlp2 : |lp| ≤ 2 := by dsimp only [lp]; rw [abs_of_pos (by linarith)]; linarith
    have hsum_le : q * (Complex.exp (z * (lm : ℝ)) - 1).im ^ 2 +
        p * (Complex.exp (z * (lp : ℝ)) - 1).im ^ 2 ≤
        (1 + 8 * ‖z‖) * b ^ 2 * z.im ^ 2 := by
      calc _ ≤ q * ((1 + 8 * ‖z‖) * lm ^ 2 * z.im ^ 2) +
               p * ((1 + 8 * ‖z‖) * lp ^ 2 * z.im ^ 2) :=
            add_le_add (mul_le_mul_of_nonneg_left (him_le lm hlm2) hq0)
              (mul_le_mul_of_nonneg_left (him_le lp hlp2) hp0)
        _ = (1 + 8 * ‖z‖) * (p * lp ^ 2 + q * lm ^ 2) * z.im ^ 2 := by ring
        _ = (1 + 8 * ‖z‖) * b ^ 2 * z.im ^ 2 := by rw [hvar_l]
    have him_sq_le : z.im ^ 2 ≤ ‖z‖ ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg z.im) (Complex.abs_im_le_norm z) 2
      simpa [sq_abs] using this
    calc q * (Complex.exp (z * (lm : ℝ)) - 1).im ^ 2 + p * (Complex.exp (z * (lp : ℝ)) - 1).im ^ 2
        ≤ b ^ 2 * z.im ^ 2 + 8 * ‖z‖ * b ^ 2 * z.im ^ 2 := by linarith
      _ ≤ b ^ 2 * z.im ^ 2 + 8 * ‖z‖ * b ^ 2 * ‖z‖ ^ 2 :=
          add_le_add_right (mul_le_mul_of_nonneg_left him_sq_le (by positivity)) _
      _ = b ^ 2 * z.im ^ 2 + 8 * b ^ 2 * ‖z‖ ^ 3 := by ring
  -- Bound E_μ[‖D‖²] and E_μ[‖D‖³]
  have hNormSq_bound : ((1 + b) * ‖Dp‖ ^ 2 + (1 - b) * ‖Dm‖ ^ 2) / 2 ≤ 4 * b ^ 2 * ‖z‖ ^ 2 := by
    have hRe_sq : ((1 + b) * Dp.re ^ 2 + (1 - b) * Dm.re ^ 2) / 2 =
        q * (Complex.exp (z * (lm : ℝ)) - 1).re ^ 2 + p * (Complex.exp (z * (lp : ℝ)) - 1).re ^ 2 := by
      have hDp_re : Dp.re = (Real.sqrt (1 + b))⁻¹ *
          (w0 * (Complex.exp (z * (lm : ℝ)) - 1).re + w1 * (Complex.exp (z * (lp : ℝ)) - 1).re) := by
        rw [hDp_basis]; simp [Complex.mul_re]
      have hDm_re : Dm.re = (Real.sqrt (1 - b))⁻¹ *
          (w0 * (Complex.exp (z * (lm : ℝ)) - 1).re - w1 * (Complex.exp (z * (lp : ℝ)) - 1).re) := by
        rw [hDm_basis]; simp [Complex.mul_re]
      rw [hDp_re, hDm_re, hparseval_sq]
    have hIm_sq : ((1 + b) * Dp.im ^ 2 + (1 - b) * Dm.im ^ 2) / 2 =
        q * (Complex.exp (z * (lm : ℝ)) - 1).im ^ 2 + p * (Complex.exp (z * (lp : ℝ)) - 1).im ^ 2 := by
      have hDp_im : Dp.im = (Real.sqrt (1 + b))⁻¹ *
          (w0 * (Complex.exp (z * (lm : ℝ)) - 1).im + w1 * (Complex.exp (z * (lp : ℝ)) - 1).im) := by
        rw [hDp_basis]; simp [Complex.mul_im]
      have hDm_im : Dm.im = (Real.sqrt (1 - b))⁻¹ *
          (w0 * (Complex.exp (z * (lm : ℝ)) - 1).im - w1 * (Complex.exp (z * (lp : ℝ)) - 1).im) := by
        rw [hDm_basis]; simp [Complex.mul_im]
      rw [hDp_im, hDm_im, hparseval_sq]
    have hnorm_eq : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w => by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have htot : ((1 + b) * ‖Dp‖ ^ 2 + (1 - b) * ‖Dm‖ ^ 2) / 2 =
        q * ‖Complex.exp (z * (lm : ℝ)) - 1‖ ^ 2 + p * ‖Complex.exp (z * (lp : ℝ)) - 1‖ ^ 2 := by
      simp_rw [hnorm_eq]; linarith
    rw [htot]
    have hlp_le : ‖z * (lp : ℝ)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by dsimp only [lp]; linarith)]
      calc ‖z‖ * lp ≤ (1 / 24) * 2 :=
            mul_le_mul hz_le (by dsimp only [lp]; linarith) (by dsimp only [lp]; linarith) (by norm_num)
        _ ≤ 1 := by norm_num
    have hlm_le : ‖z * (lm : ℝ)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hlm1 : |lm| ≤ 1 := by dsimp only [lm]; rw [abs_neg, abs_of_nonneg (by linarith)]; linarith
      calc ‖z‖ * |lm| ≤ (1 / 24) * 1 := mul_le_mul hz_le hlm1 (abs_nonneg _) (by norm_num)
        _ ≤ 1 := by norm_num
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_cexp_sub_one_le hlm_le) 2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_cexp_sub_one_le hlp_le) 2
    rw [mul_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] at h1 h2
    calc q * ‖Complex.exp (z * (lm : ℝ)) - 1‖ ^ 2 + p * ‖Complex.exp (z * (lp : ℝ)) - 1‖ ^ 2
        ≤ q * (2 ^ 2 * (‖z‖ ^ 2 * lm ^ 2)) + p * (2 ^ 2 * (‖z‖ ^ 2 * lp ^ 2)) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 hq0) (mul_le_mul_of_nonneg_left h2 hp0)
      _ = 4 * (p * lp ^ 2 + q * lm ^ 2) * ‖z‖ ^ 2 := by ring
      _ = 4 * b ^ 2 * ‖z‖ ^ 2 := by rw [hvar_l]
  have hCub_bound : ((1 + b) * ‖Dp‖ ^ 3 + (1 - b) * ‖Dm‖ ^ 3) / 2 ≤
      48 * (b ^ 2 / s) * ‖z‖ ^ 3 := by
    have h1 : ‖Dp‖ ^ 3 ≤ (12 * ‖z‖ / s) * ‖Dp‖ ^ 2 := by
      rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_right hDp_norm (sq_nonneg _)
    have h2 : ‖Dm‖ ^ 3 ≤ (12 * ‖z‖ / s) * ‖Dm‖ ^ 2 := by
      rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_right hDm_norm (sq_nonneg _)
    calc ((1 + b) * ‖Dp‖ ^ 3 + (1 - b) * ‖Dm‖ ^ 3) / 2
        ≤ (12 * ‖z‖ / s) * (((1 + b) * ‖Dp‖ ^ 2 + (1 - b) * ‖Dm‖ ^ 2) / 2) := by
          have := add_le_add (mul_le_mul_of_nonneg_left h1 h1p.le)
            (mul_le_mul_of_nonneg_left h2 h1m.le)
          linarith
      _ ≤ (12 * ‖z‖ / s) * (4 * b ^ 2 * ‖z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hNormSq_bound (by positivity)
      _ = 48 * (b ^ 2 / s) * ‖z‖ ^ 3 := by ring
  -- Combine via norm_one_add_le_quadratic and 1 + t ≤ exp t
  have hqp := norm_one_add_le_quadratic hDp_half
  have hqm := norm_one_add_le_quadratic hDm_half
  have heqp : 1 + Dp = Complex.exp (z * (s : ℝ)) * (Complex.cosh z - Complex.sinh z * ((1 - b) / s : ℝ)) := by
    dsimp only [Dp]; ring
  have heqm : 1 + Dm = Complex.exp (z * (s : ℝ)) * (Complex.cosh z - Complex.sinh z * ((1 + b) / s : ℝ)) := by
    dsimp only [Dm]; ring
  rw [← heqp, ← heqm]
  have hlin : ((1 + b) * ‖1 + Dp‖ + (1 - b) * ‖1 + Dm‖) / 2 ≤
      1 + b ^ 2 * z.re ^ 2 / 2 + 54 * (b ^ 2 / s) * ‖z‖ ^ 3 := by
    have hcomb : ((1 + b) * ‖1 + Dp‖ + (1 - b) * ‖1 + Dm‖) / 2 ≤
        1 + ((1 + b) * Dp.re + (1 - b) * Dm.re) / 2 +
        (((1 + b) * Dp.im ^ 2 + (1 - b) * Dm.im ^ 2) / 2) / 2 +
        ((1 + b) * ‖Dp‖ ^ 3 + (1 - b) * ‖Dm‖ ^ 3) / 2 := by
      have := add_le_add (mul_le_mul_of_nonneg_left hqp h1p.le)
        (mul_le_mul_of_nonneg_left hqm h1m.le)
      linarith
    have h6 : 6 * b ^ 2 * ‖z‖ ^ 3 ≤ 6 * (b ^ 2 / s) * ‖z‖ ^ 3 := by
      have hbs : b ^ 2 ≤ b ^ 2 / s := by
        rw [le_div_iff₀ hs_pos]; exact mul_le_of_le_one_right (sq_nonneg b) hs_le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbs (by norm_num)) (by positivity)
    linarith
  exact hlin.trans (by linarith [Real.add_one_le_exp (b ^ 2 * z.re ^ 2 / 2 + 54 * (b ^ 2 / s) * ‖z‖ ^ 3)])

private lemma prod_le_prod_nonneg {α : Type*} (s : Finset α) {f g : α → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hga : 0 ≤ g a := hfa.trans (hfg a (Finset.mem_insert_self a s))
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi))) hfs hga

/-- Product-level `L₁`-weighted bound `E_unif[u |e^{ζ K} u|] ≤ exp(V x² / 2 + 54 V H ‖ζ‖³)`. -/
lemma unifAvg_u_mul_norm_expK_le {I : Type} [Fintype I] {w b : I → ℝ}
    (hw : ∀ i, 0 < w i) (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, b i < 1)
    {V H : ℝ} (hH0 : 0 ≤ H) (hV : ∑ i : I, (w i) ^ 2 * (b i) ^ 2 ≤ V)
    (hH : ∀ i, w i ≤ H * coordS b i)
    {ζ : ℂ} (hζH : ‖ζ‖ * H ≤ 1 / 24) :
    unifAvg (fun x => sqrtDensity b x * ‖spectralApply w b (fun k => Complex.exp (ζ * (k : ℂ))) x‖) ≤
      Real.exp (V * ζ.re ^ 2 / 2 + 54 * V * H * ‖ζ‖ ^ 3) := by
  have hb_abs : ∀ i, |b i| ≤ 1 := fun i => by rw [abs_of_nonneg (hb0 i)]; exact (hb1 i).le
  have hfactor : (fun x : Cube I =>
      sqrtDensity b x * ‖spectralApply w b (fun k => Complex.exp (ζ * (k : ℂ))) x‖) =
      fun x => ∏ i : I, ((1 + b i * sgn (x i)) *
        ‖Complex.exp (ζ * (w i * coordS b i : ℝ)) *
          (Complex.cosh (ζ * (w i : ℝ)) -
           Complex.sinh (ζ * (w i : ℝ)) * ((1 - b i * sgn (x i)) / coordS b i : ℝ))‖) := by
    ext x
    rw [spectralApply_exp_eq_prod w b ζ x, norm_prod]
    unfold sqrtDensity
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hs_pos : 0 < coordS b i := by
      unfold coordS; exact Real.sqrt_pos.mpr (by nlinarith [hb0 i, hb1 i])
    have h1p : 0 < 1 + b i * bit i x := by
      have : |b i * bit i x| < 1 := by
        rw [abs_mul, abs_of_nonneg (hb0 i), bit, abs_sgn, mul_one]; exact hb1 i
      linarith [neg_abs_le (b i * bit i x)]
    have h1m : 0 < 1 - b i * bit i x := by
      have : |b i * bit i x| < 1 := by
        rw [abs_mul, abs_of_nonneg (hb0 i), bit, abs_sgn, mul_one]; exact hb1 i
      linarith [le_abs_self (b i * bit i x)]
    have hratio : Real.sqrt (1 - b i * bit i x) =
        Real.sqrt (1 + b i * bit i x) * ((1 - b i * bit i x) / coordS b i) := by
      have hsq : Real.sqrt (1 + b i * bit i x) * Real.sqrt (1 - b i * bit i x) = coordS b i := by
        unfold coordS; rw [← Real.sqrt_mul h1p.le]
        have : (1 + b i * bit i x) * (1 - b i * bit i x) = 1 - (b i) ^ 2 := by
          have : (bit i x) ^ 2 = 1 := sgn_sq (x i)
          nlinarith
        rw [this]
      rw [mul_div_assoc', ← hsq]
      have hne : Real.sqrt (1 + b i * bit i x) ≠ 0 := (Real.sqrt_pos.mpr h1p).ne'
      have hne2 : Real.sqrt (1 - b i * bit i x) ≠ 0 := (Real.sqrt_pos.mpr h1m).ne'
      have hsq2 : Real.sqrt (1 - b i * bit i x) * Real.sqrt (1 - b i * bit i x) = 1 - b i * bit i x :=
        Real.mul_self_sqrt h1m.le
      field_simp [hne, hne2]; linarith
    have hpull : Complex.cosh (ζ * (w i : ℝ)) * (Real.sqrt (1 + b i * bit i x) : ℂ) -
        Complex.sinh (ζ * (w i : ℝ)) * (Real.sqrt (1 - b i * bit i x) : ℂ) =
        (Real.sqrt (1 + b i * bit i x) : ℂ) *
          (Complex.cosh (ζ * (w i : ℝ)) -
           Complex.sinh (ζ * (w i : ℝ)) * ((1 - b i * bit i x) / coordS b i : ℝ)) := by
      rw [hratio]; push_cast; ring
    rw [hpull, mul_left_comm (Complex.exp _), norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), ← mul_assoc, Real.mul_self_sqrt h1p.le]
    rfl
  rw [hfactor, unifAvg_prod_factor_real (fun i c => (1 + b i * sgn c) *
    ‖Complex.exp (ζ * (w i * coordS b i : ℝ)) *
      (Complex.cosh (ζ * (w i : ℝ)) -
       Complex.sinh (ζ * (w i : ℝ)) * ((1 - b i * sgn c) / coordS b i : ℝ))‖)]
  calc ∏ i : I, (((1 + b i * sgn true) *
          ‖Complex.exp (ζ * (w i * coordS b i : ℝ)) *
            (Complex.cosh (ζ * (w i : ℝ)) -
             Complex.sinh (ζ * (w i : ℝ)) * ((1 - b i * sgn true) / coordS b i : ℝ))‖ +
        (1 + b i * sgn false) *
          ‖Complex.exp (ζ * (w i * coordS b i : ℝ)) *
            (Complex.cosh (ζ * (w i : ℝ)) -
             Complex.sinh (ζ * (w i : ℝ)) * ((1 - b i * sgn false) / coordS b i : ℝ))‖) / 2)
      ≤ ∏ i : I, Real.exp ((w i) ^ 2 * (b i) ^ 2 * ζ.re ^ 2 / 2 +
          54 * ((w i) ^ 2 * (b i) ^ 2) * H * ‖ζ‖ ^ 3) := by
        refine prod_le_prod_nonneg Finset.univ (fun i _ => ?_) (fun i _ => ?_)
        · have h1 : 0 ≤ 1 + b i * sgn true := by simp [sgn]; linarith [hb0 i]
          have h2 : 0 ≤ 1 + b i * sgn false := by simp [sgn]; linarith [hb1 i]
          positivity
        · have hzi : ‖ζ * (w i : ℝ)‖ ≤ coordS b i / 24 := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw i).le]
            calc ‖ζ‖ * w i ≤ ‖ζ‖ * (H * coordS b i) :=
                  mul_le_mul_of_nonneg_left (hH i) (norm_nonneg _)
              _ = (‖ζ‖ * H) * coordS b i := by ring
              _ ≤ (1 / 24) * coordS b i :=
                  mul_le_mul_of_nonneg_right hζH (Real.sqrt_nonneg _)
              _ = coordS b i / 24 := by ring
          have h1 := single_coord_smooth_bound (s := coordS b i) (hb0 i) (hb1 i) rfl hzi
          have heq1 : ζ * (w i : ℝ) * (coordS b i : ℝ) = ζ * (w i * coordS b i : ℝ) := by
            push_cast; ring
          rw [heq1] at h1
          have hsgn : (1 + b i * sgn true) = 1 + b i ∧ (1 + b i * sgn false) = 1 - b i ∧
              (1 - b i * sgn true) = 1 - b i ∧ (1 - b i * sgn false) = 1 + b i := by
            simp [sgn]; ring_nf
          rw [hsgn.1, hsgn.2.1, hsgn.2.2.1, hsgn.2.2.2]
          refine h1.trans (Real.exp_le_exp.mpr ?_)
          have hre : (ζ * (w i : ℝ)).re = ζ.re * w i := by simp
          have hnorm : ‖ζ * (w i : ℝ)‖ = ‖ζ‖ * w i := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw i).le]
          rw [hre, hnorm]
          have hs_pos : 0 < coordS b i := by
            unfold coordS; exact Real.sqrt_pos.mpr (by nlinarith [hb0 i, hb1 i])
          have hwi_s : w i / coordS b i ≤ H := (div_le_iff₀ hs_pos).mpr (hH i)
          have hcub : 54 * ((b i) ^ 2 / coordS b i) * (‖ζ‖ * w i) ^ 3 ≤
              54 * ((w i) ^ 2 * (b i) ^ 2) * H * ‖ζ‖ ^ 3 := by
            have : 54 * ((b i) ^ 2 / coordS b i) * (‖ζ‖ * w i) ^ 3 =
                54 * ((w i) ^ 2 * (b i) ^ 2) * (w i / coordS b i) * ‖ζ‖ ^ 3 := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hwi_s (by positivity)) (by positivity)
          linarith [show (b i) ^ 2 * (ζ.re * w i) ^ 2 / 2 = (w i) ^ 2 * (b i) ^ 2 * ζ.re ^ 2 / 2 by ring]
    _ = Real.exp ((∑ i : I, (w i) ^ 2 * (b i) ^ 2) * ζ.re ^ 2 / 2 +
          54 * (∑ i : I, (w i) ^ 2 * (b i) ^ 2) * H * ‖ζ‖ ^ 3) := by
        rw [← Real.exp_sum]
        congr 1
        rw [Finset.sum_add_distrib]
        congr 1
        · rw [← Finset.sum_div, ← Finset.sum_mul]
        · have : ∀ i : I, 54 * (w i ^ 2 * b i ^ 2) * H * ‖ζ‖ ^ 3 =
              (54 * H * ‖ζ‖ ^ 3) * (w i ^ 2 * b i ^ 2) := fun i => by ring
          simp_rw [this, ← Finset.mul_sum]; ring
    _ ≤ Real.exp (V * ζ.re ^ 2 / 2 + 54 * V * H * ‖ζ‖ ^ 3) := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : (∑ i : I, (w i) ^ 2 * (b i) ^ 2) * ζ.re ^ 2 / 2 ≤ V * ζ.re ^ 2 / 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hV (sq_nonneg _)) (by norm_num)
        have h2 : 54 * (∑ i : I, (w i) ^ 2 * (b i) ^ 2) * H * ‖ζ‖ ^ 3 ≤ 54 * V * H * ‖ζ‖ ^ 3 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV (by norm_num)) hH0)
            (by positivity)
        linarith

/-- Spectral `L₂` bound `∑_J exp(2 t (2 w(J) - S)) û(J)² ≤ exp(2 V t² + 16 V H t³)`. -/
lemma spectral_mgf_le {I : Type} [Fintype I] {w b : I → ℝ}
    (hw : ∀ i, 0 < w i) (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, b i < 1)
    {V H : ℝ} (hH0 : 0 ≤ H) (hV : ∑ i : I, (w i) ^ 2 * (b i) ^ 2 ≤ V)
    (hH : ∀ i, w i ≤ H * coordS b i)
    {t : ℝ} (ht : 0 ≤ t) (htH : 4 * t * H ≤ 1) :
    ∑ J : Finset I, Real.exp (2 * t * (2 * (∑ i ∈ J, w i) - totalS w b)) *
        (walshCoeff (sqrtDensity b) J) ^ 2 ≤
      Real.exp (2 * V * t ^ 2 + 16 * V * H * t ^ 3) := by
  have hb_abs : ∀ i, |b i| ≤ 1 := fun i => by rw [abs_of_nonneg (hb0 i)]; exact (hb1 i).le
  have hprod : ∑ J : Finset I, Real.exp (2 * t * (2 * (∑ i ∈ J, w i) - totalS w b)) *
        (walshCoeff (sqrtDensity b) J) ^ 2 =
      ∏ i : I, ((1 + coordS b i) / 2 * Real.exp (-2 * t * w i * (1 - coordS b i)) +
                (1 - coordS b i) / 2 * Real.exp (2 * t * w i * (1 + coordS b i))) := by
    have hcomm : ∏ i : I, ((1 + coordS b i) / 2 * Real.exp (-2 * t * w i * (1 - coordS b i)) +
          (1 - coordS b i) / 2 * Real.exp (2 * t * w i * (1 + coordS b i))) =
        ∏ i : I, ((1 - coordS b i) / 2 * Real.exp (2 * t * w i * (1 + coordS b i)) +
          (1 + coordS b i) / 2 * Real.exp (-2 * t * w i * (1 - coordS b i))) :=
      Finset.prod_congr rfl fun i _ => add_comm _ _
    rw [hcomm, Fintype.prod_add]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [walshCoeff_sqrtDensity_sq hb_abs J, ← Finset.prod_mul_prod_compl J]
    have h1 : (∏ i ∈ J, if i ∈ J then (1 - coordS b i) / 2 else (1 + coordS b i) / 2) =
        ∏ i ∈ J, (1 - coordS b i) / 2 := Finset.prod_congr rfl fun i hi => by simp [hi]
    have h2 : (∏ i ∈ Jᶜ, if i ∈ J then (1 - coordS b i) / 2 else (1 + coordS b i) / 2) =
        ∏ i ∈ Jᶜ, (1 + coordS b i) / 2 := Finset.prod_congr rfl fun i hi => by
          have : i ∉ J := Finset.mem_compl.mp hi; simp [this]
    rw [h1, h2]
    simp_rw [Finset.prod_mul_distrib]
    have hexp : (∏ i ∈ Jᶜ, Real.exp (-2 * t * w i * (1 - coordS b i))) *
        (∏ i ∈ J, Real.exp (2 * t * w i * (1 + coordS b i))) =
        Real.exp (2 * t * (2 * (∑ i ∈ J, w i) - totalS w b)) := by
      rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add]
      congr 1
      have hA : ∑ i ∈ Jᶜ, -2 * t * w i * (1 - coordS b i) =
          -2 * t * ((∑ i ∈ Jᶜ, w i) - ∑ i ∈ Jᶜ, w i * coordS b i) := by
        have : ∀ i, -2 * t * w i * (1 - coordS b i) = (-2 * t) * (w i - w i * coordS b i) := fun i => by ring
        simp_rw [this, ← Finset.mul_sum, Finset.sum_sub_distrib]
      have hB : ∑ i ∈ J, 2 * t * w i * (1 + coordS b i) =
          2 * t * ((∑ i ∈ J, w i) + ∑ i ∈ J, w i * coordS b i) := by
        have : ∀ i, 2 * t * w i * (1 + coordS b i) = (2 * t) * (w i + w i * coordS b i) := fun i => by ring
        simp_rw [this, ← Finset.mul_sum, Finset.sum_add_distrib]
      have hR : (∑ i ∈ Jᶜ, w i * coordS b i) + ∑ i ∈ J, w i * coordS b i = totalR w b := by
        rw [Finset.sum_compl_add_sum]; rfl
      have hW : (∑ i ∈ Jᶜ, w i) + ∑ i ∈ J, w i = totalW w := by
        rw [Finset.sum_compl_add_sum]; rfl
      have hcomb : -2 * t * ((∑ i ∈ Jᶜ, w i) - ∑ i ∈ Jᶜ, w i * coordS b i) +
          2 * t * ((∑ i ∈ J, w i) + ∑ i ∈ J, w i * coordS b i) =
          2 * t * (2 * ∑ i ∈ J, w i - ((∑ i ∈ Jᶜ, w i + ∑ i ∈ J, w i) -
            (∑ i ∈ Jᶜ, w i * coordS b i + ∑ i ∈ J, w i * coordS b i))) := by ring
      rw [hA, hB, hcomb, hW, hR]; rfl
    rw [← hexp]; ring
  rw [hprod]
  calc ∏ i : I, ((1 + coordS b i) / 2 * Real.exp (-2 * t * w i * (1 - coordS b i)) +
          (1 - coordS b i) / 2 * Real.exp (2 * t * w i * (1 + coordS b i)))
      ≤ ∏ i : I, Real.exp (2 * ((w i) ^ 2 * (b i) ^ 2) * t ^ 2 +
          16 * ((w i) ^ 2 * (b i) ^ 2) * H * t ^ 3) := by
        refine prod_le_prod_nonneg Finset.univ (fun i _ => ?_) (fun i _ => ?_)
        · have hs1 : coordS b i ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [hb0 i])
          have hs0 : 0 ≤ coordS b i := Real.sqrt_nonneg _
          positivity
        · have hs0 : 0 ≤ coordS b i := Real.sqrt_nonneg _
          have hs1 : coordS b i ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [hb0 i])
          have hs_sq : (coordS b i) ^ 2 = 1 - (b i) ^ 2 := Real.sq_sqrt (by nlinarith [hb0 i, hb1 i])
          have hw_le : w i ≤ H := le_trans (hH i) (mul_le_of_le_one_right hH0 hs1)
          have hr1 : |-2 * t * w i * (1 - coordS b i)| ≤ 1 := by
            rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_nonneg ht, abs_of_nonneg (hw i).le, abs_of_nonneg (by linarith)]
            calc 2 * t * w i * (1 - coordS b i) ≤ 2 * t * H * 1 := by
                  exact mul_le_mul (mul_le_mul_of_nonneg_left hw_le (by positivity))
                    (by linarith) (by linarith) (by positivity)
              _ ≤ 1 := by linarith
          have hr2 : |2 * t * w i * (1 + coordS b i)| ≤ 1 := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_nonneg ht, abs_of_nonneg (hw i).le, abs_of_nonneg (by linarith)]
            calc 2 * t * w i * (1 + coordS b i) ≤ 2 * t * H * 2 := by
                  exact mul_le_mul (mul_le_mul_of_nonneg_left hw_le (by positivity))
                    (by linarith) (by linarith) (by positivity)
              _ = 4 * t * H := by ring
              _ ≤ 1 := htH
          have he1 := real_exp_le_cubic hr1
          have he2 := real_exp_le_cubic hr2
          have ha1 : |-2 * t * w i * (1 - coordS b i)| = 2 * t * w i * (1 - coordS b i) := by
            rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_nonneg ht, abs_of_nonneg (hw i).le, abs_of_nonneg (by linarith)]
          have ha2 : |2 * t * w i * (1 + coordS b i)| = 2 * t * w i * (1 + coordS b i) := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_nonneg ht, abs_of_nonneg (hw i).le, abs_of_nonneg (by linarith)]
          rw [ha1] at he1; rw [ha2] at he2
          have hlin : (1 + coordS b i) / 2 * Real.exp (-2 * t * w i * (1 - coordS b i)) +
              (1 - coordS b i) / 2 * Real.exp (2 * t * w i * (1 + coordS b i)) ≤
              1 + 2 * ((w i) ^ 2 * (b i) ^ 2) * t ^ 2 + 16 * ((w i) ^ 2 * (b i) ^ 2) * H * t ^ 3 := by
            have hstep := add_le_add
              (mul_le_mul_of_nonneg_left he1 (by linarith : 0 ≤ (1 + coordS b i) / 2))
              (mul_le_mul_of_nonneg_left he2 (by linarith : 0 ≤ (1 - coordS b i) / 2))
            have hident :
                (1 + coordS b i) / 2 * (1 + -2 * t * w i * (1 - coordS b i) +
                  (-2 * t * w i * (1 - coordS b i)) ^ 2 / 2 + (2 * t * w i * (1 - coordS b i)) ^ 3) +
                (1 - coordS b i) / 2 * (1 + 2 * t * w i * (1 + coordS b i) +
                  (2 * t * w i * (1 + coordS b i)) ^ 2 / 2 + (2 * t * w i * (1 + coordS b i)) ^ 3) =
                1 + 2 * (1 - (coordS b i) ^ 2) * (w i) ^ 2 * t ^ 2 +
                  8 * (1 - (coordS b i) ^ 2) * (1 + (coordS b i) ^ 2) * (w i) ^ 3 * t ^ 3 := by
              ring
            rw [hident] at hstep
            have h1s : 1 - (coordS b i) ^ 2 = (b i) ^ 2 := by linarith
            rw [h1s] at hstep
            have hcub : 8 * (b i) ^ 2 * (1 + (coordS b i) ^ 2) * (w i) ^ 3 * t ^ 3 ≤
                16 * ((w i) ^ 2 * (b i) ^ 2) * H * t ^ 3 := by
              have h12 : 1 + (coordS b i) ^ 2 ≤ 2 := by nlinarith
              have hw3 : (w i) ^ 3 ≤ (w i) ^ 2 * H := by nlinarith [sq_nonneg (w i)]
              have hprod1 : (1 + (coordS b i) ^ 2) * (w i) ^ 3 ≤ 2 * ((w i) ^ 2 * H) :=
                mul_le_mul h12 hw3 (pow_nonneg (hw i).le 3) (by norm_num)
              have hfac : 0 ≤ 8 * (b i) ^ 2 * t ^ 3 := by positivity
              calc 8 * (b i) ^ 2 * (1 + (coordS b i) ^ 2) * (w i) ^ 3 * t ^ 3
                  = (8 * (b i) ^ 2 * t ^ 3) * ((1 + (coordS b i) ^ 2) * (w i) ^ 3) := by ring
                _ ≤ (8 * (b i) ^ 2 * t ^ 3) * (2 * ((w i) ^ 2 * H)) :=
                    mul_le_mul_of_nonneg_left hprod1 hfac
                _ = 16 * ((w i) ^ 2 * (b i) ^ 2) * H * t ^ 3 := by ring
            linarith
          exact hlin.trans (by linarith [Real.add_one_le_exp (2 * ((w i) ^ 2 * (b i) ^ 2) * t ^ 2 +
            16 * ((w i) ^ 2 * (b i) ^ 2) * H * t ^ 3)])
    _ = Real.exp (2 * (∑ i : I, (w i) ^ 2 * (b i) ^ 2) * t ^ 2 +
          16 * (∑ i : I, (w i) ^ 2 * (b i) ^ 2) * H * t ^ 3) := by
        rw [← Real.exp_sum]
        congr 1
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
          ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ Real.exp (2 * V * t ^ 2 + 16 * V * H * t ^ 3) := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : 2 * (∑ i : I, (w i) ^ 2 * (b i) ^ 2) * t ^ 2 ≤ 2 * V * t ^ 2 := by
          nlinarith [sq_nonneg t]
        have h2 : 16 * (∑ i : I, (w i) ^ 2 * (b i) ^ 2) * H * t ^ 3 ≤ 16 * V * H * t ^ 3 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV (by norm_num)) hH0)
            (by positivity)
        linarith

/-- Normalizing a nonnegative density `g` to mass `1` at most doubles its `ℓ₁` error from `μ`. -/
lemma l1_normalize_le {I : Type} [Fintype I] {g μ : Cube I → ℝ}
    (hg : ∀ x, 0 ≤ g x) (hμ : unifAvg μ = 1) (hpos : 0 < unifAvg g) :
    unifAvg (fun x => |(unifAvg g)⁻¹ * g x - μ x|) ≤
      2 * unifAvg (fun x => |g x - μ x|) := by
  have htri : unifAvg (fun x => |(unifAvg g)⁻¹ * g x - μ x|) ≤
      unifAvg (fun x => |(unifAvg g)⁻¹ * g x - g x|) + unifAvg (fun x => |g x - μ x|) := by
    rw [← unifAvg_add]
    refine unifAvg_mono fun x => ?_
    have : (unifAvg g)⁻¹ * g x - μ x = ((unifAvg g)⁻¹ * g x - g x) + (g x - μ x) := by ring
    rw [this]; exact abs_add_le _ _
  have h1 : unifAvg (fun x => |(unifAvg g)⁻¹ * g x - g x|) = |1 - unifAvg g| := by
    have heq : (fun x : Cube I => |(unifAvg g)⁻¹ * g x - g x|) =
        fun x => |(unifAvg g)⁻¹ - 1| * g x := by
      ext x
      rw [show (unifAvg g)⁻¹ * g x - g x = ((unifAvg g)⁻¹ - 1) * g x by ring,
        abs_mul, abs_of_nonneg (hg x)]
    have hmul_abs : |(unifAvg g)⁻¹ - 1| * unifAvg g = |1 - unifAvg g| := by
      calc |(unifAvg g)⁻¹ - 1| * unifAvg g = |(unifAvg g)⁻¹ - 1| * |unifAvg g| := by
            rw [abs_of_pos hpos]
        _ = |((unifAvg g)⁻¹ - 1) * unifAvg g| := (abs_mul _ _).symm
        _ = |1 - unifAvg g| := by rw [sub_mul, inv_mul_cancel₀ hpos.ne', one_mul]
    rw [heq, unifAvg_mul_left, hmul_abs]
  have h2 : |1 - unifAvg g| ≤ unifAvg (fun x => |g x - μ x|) := by
    have hdiff : 1 - unifAvg g = unifAvg (fun x => μ x - g x) := by
      rw [unifAvg_sub, hμ]
    rw [hdiff]
    calc |unifAvg (fun x => μ x - g x)| ≤ unifAvg (fun x => |μ x - g x|) :=
          norm_unifAvg_le (fun x => μ x - g x)
      _ = unifAvg (fun x => |g x - μ x|) := by
          congr 1; ext x; exact abs_sub_comm _ _
  linarith

private lemma integral_Ioi_zpow_neg_succ {R : ℝ} (hR : 0 < R) {m : ℕ} (hm : 1 ≤ m) :
    IntegrableOn (fun ξ : ℝ => ξ ^ (-(m + 1 : ℤ))) (Set.Ioi R) ∧
    ∫ ξ in Set.Ioi R, ξ ^ (-(m + 1 : ℤ)) = R ^ (-(m : ℤ)) / m := by
  have hint_pow : IntegrableOn (fun ξ : ℝ => ξ ^ (-(m + 1 : ℤ))) (Set.Ioi R) := by
    have h := integrableOn_Ioi_rpow_of_lt (a := -((m + 1 : ℕ) : ℝ)) (c := R) (by
      push_cast; linarith [show (1 : ℝ) ≤ m from by exact_mod_cast hm]) hR
    refine h.congr_fun (fun ξ hξ => ?_) measurableSet_Ioi
    dsimp only
    rw [← Real.rpow_intCast ξ (-(m + 1 : ℤ))]
    congr 1; push_cast; ring
  refine ⟨hint_pow, ?_⟩
  have hderiv : ∀ ξ ∈ Set.Ioi R,
      HasDerivAt (fun t : ℝ => -(t ^ (-(m : ℤ)) / (m : ℝ))) (ξ ^ (-(m + 1 : ℤ))) ξ := by
    intro ξ hξ
    have hξ_pos : 0 < ξ := lt_trans hR hξ
    have h1 : HasDerivAt (fun t : ℝ => t ^ (-(m : ℤ))) ((-(m : ℤ) : ℝ) * ξ ^ (-(m : ℤ) - 1)) ξ := by
      simpa using hasDerivAt_zpow (-(m : ℤ)) ξ (Or.inl hξ_pos.ne')
    have h2 := (h1.div_const (m : ℝ)).neg
    convert h2 using 1
    have hm0 : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
    have hexp : -(m : ℤ) - 1 = -(m + 1 : ℤ) := by omega
    rw [hexp]; push_cast; field_simp [hm0]
  have hcont : ContinuousWithinAt (fun t : ℝ => -(t ^ (-(m : ℤ)) / (m : ℝ))) (Set.Ici R) R := by
    have h1 : ContinuousAt (fun t : ℝ => t ^ (-(m : ℤ))) R :=
      continuousAt_zpow₀ R (-(m : ℤ)) (Or.inl hR.ne')
    exact ((h1.div_const (m : ℝ)).neg).continuousWithinAt
  have htend : Tendsto (fun t : ℝ => -(t ^ (-(m : ℤ)) / (m : ℝ))) atTop (nhds 0) := by
    have h1 : Tendsto (fun t : ℝ => (t ^ m)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by omega : m ≠ 0))
    have h2 : (fun t : ℝ => -(t ^ (-(m : ℤ)) / (m : ℝ))) =
        fun t => -((m : ℝ)⁻¹ * (t ^ m)⁻¹) := by
      ext t; rw [zpow_neg, zpow_natCast, div_eq_inv_mul]
    rw [h2]
    simpa using (h1.const_mul (m : ℝ)⁻¹).neg
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint_pow htend
  simpa using h

private lemma continuous_finset_sum' {α X E : Type*} [TopologicalSpace X]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    (s : Finset α) (f : α → X → E) (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x => ∑ a ∈ s, f a x) := by
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    have hfun : (fun x => ∑ b ∈ insert a s, f b x) = fun x => f a x + ∑ b ∈ s, f b x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma integral_finset_sum_eq {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset α) (f : α → ℝ → E) (hf : ∀ a ∈ s, Integrable (f a)) :
    Integrable (fun ξ => ∑ a ∈ s, f a ξ) ∧
    ∑ a ∈ s, ∫ ξ : ℝ, f a ξ = ∫ ξ : ℝ, ∑ a ∈ s, f a ξ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨hs_int, hs_eq⟩ := ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
    have ha_int := hf a (Finset.mem_insert_self a s)
    have hfun : (fun ξ : ℝ => ∑ b ∈ insert a s, f b ξ) = fun ξ => f a ξ + ∑ b ∈ s, f b ξ := by
      ext ξ; exact Finset.sum_insert ha
    refine ⟨hfun ▸ ha_int.add hs_int, ?_⟩
    rw [Finset.sum_insert ha, hs_eq, ← integral_add ha_int hs_int, hfun]

set_option maxHeartbeats 400000 in
/-- **Smoothing estimate** (Eq. `smoothLaw` in `main.tex`):
For `0 < η < 1 / 8`, there exist `c > 0` and `C > 0` depending only on `η` such that for any
product law in normalized units with `∑ w_i² b_i² ≤ V ≤ 1` and `max_i w_i / s_i ≤ H`, whenever
`x ≥ 2` and `x H ≤ c`, a probability density of degree `≤ S + (1 - η) x` achieves `ℓ₁` error
at most `C exp((-1 + V / 2 + 3 η) x²)`. -/
theorem smoothing_estimate {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 8) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {I : Type} [Fintype I] (w b : I → ℝ),
        (∀ i, 0 < w i) → (∀ i, 0 ≤ b i) → (∀ i, b i < 1) →
        ∀ {V H x : ℝ}, 0 ≤ V → V ≤ 1 → 0 ≤ H →
          (∑ i : I, (w i) ^ 2 * (b i) ^ 2 ≤ V) →
          (∀ i, w i ≤ H * coordS b i) →
          2 ≤ x → x * H ≤ c →
          approxError .prob w b (totalS w b + (1 - η) * x) ≤
            C * Real.exp ((-1 + V / 2 + 3 * η) * x ^ 2) := by
  let B : ℝ := 4 * Real.exp 4 / η
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  let c : ℝ := min (1 / (24 * (1 + B))) (η / (54 * (1 + B) ^ 3))
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  let C : ℝ := 4 * (B / Real.pi + 2) + 2
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  refine ⟨c, C, hc_pos, hC_pos, fun {I} _ w b hw hb0 hb1 {V H x} hV0 hV1 hH0 hV hH hx hxH => ?_⟩
  have hx_pos : 0 < x := by linarith
  have hb_abs : ∀ i, |b i| ≤ 1 := fun i => by rw [abs_of_nonneg (hb0 i)]; exact (hb1 i).le
  have hS_nonneg : 0 ≤ totalS w b := by
    unfold totalS totalW totalR
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun i _ => ?_
    have hs1 : coordS b i ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [hb0 i])
    nlinarith [hw i]
  have hdeg_nonneg : 0 ≤ totalS w b + (1 - η) * x := by nlinarith
  -- Choose m = ⌈x²⌉₊ ≥ 4
  let m : ℕ := Nat.ceil (x ^ 2)
  have hm_ge_x2 : x ^ 2 ≤ (m : ℝ) := Nat.le_ceil (x ^ 2)
  have hm_le : (m : ℝ) ≤ x ^ 2 + 1 := by
    have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ x ^ 2)
    linarith
  have hm_ge4 : 4 ≤ m := by
    have : (4 : ℝ) ≤ (m : ℝ) := by nlinarith
    exact_mod_cast this
  have hm1 : 1 ≤ m := by omega
  obtain ⟨ρ, hρ_bounds, hρ_zero, hρ_one, hφ_unif, hφ_decay, hρ_inv⟩ :=
    exists_smooth_cutoff hx_pos hη0 (by linarith) hm1
  let δ : ℝ := η * x / m
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  let φ : ℝ → ℂ := fun ξ =>
    let ζ : ℂ := (x : ℂ) + ↑(2 * Real.pi * ξ) * Complex.I
    Complex.exp (-(ζ * ((1 - 2 * η) * x : ℝ))) / ζ *
      ((1 - Complex.exp (-(ζ * (δ : ℝ)))) / (ζ * (δ : ℝ))) ^ m
  -- Define r = ρ(K) u and g = ((1 - ρ(K)) u)² = (u - r)²
  let u := sqrtDensity b
  let r : Cube I → ℝ := spectralApplyReal w b ρ
  let g : Cube I → ℝ := fun z => (u z - r z) ^ 2
  -- Show g has weighted degree ≤ S + (1 - η) x
  have hdeg_ur : HasWeightedDeg w ((totalS w b + (1 - η) * x) / 2) (fun z => u z - r z) := by
    intro J hJ
    unfold walshCoeff
    have hsub : (fun z : Cube I => (u z - r z) * walsh J z) =
        fun z => u z * walsh J z - r z * walsh J z := by ext z; ring
    rw [hsub, unifAvg_sub]
    change walshCoeff u J - walshCoeff (spectralApplyReal w b ρ) J = 0
    rw [walshCoeff_spectralApplyReal]
    have hk : (1 - η) * x ≤ 2 * (∑ i ∈ J, w i) - totalS w b := by linarith
    rw [hρ_one _ hk, one_mul, sub_self]
  have hdeg_g : HasWeightedDeg w (totalS w b + (1 - η) * x) g := by
    have heq : g = fun z => (u z - r z) * (u z - r z) := by ext z; dsimp only [g]; ring
    rw [heq]
    have hmul := hasWeightedDeg_mul (fun i => (hw i).le) hdeg_ur hdeg_ur
    have hsum : (totalS w b + (1 - η) * x) / 2 + (totalS w b + (1 - η) * x) / 2 =
        totalS w b + (1 - η) * x := by ring
    rwa [hsum] at hmul
  -- Bound E_unif |g - μ| ≤ 2 E_unif (u |r|) + E_unif (r²)
  have hL1_g : unifAvg (fun z => |g z - prodDensity b z|) ≤
      2 * unifAvg (fun z => u z * |r z|) + unifAvg (fun z => (r z) ^ 2) := by
    have h1 : ∀ z : Cube I, |g z - prodDensity b z| ≤ 2 * (u z * |r z|) + (r z) ^ 2 := by
      intro z
      rw [← sqrtDensity_sq hb_abs z]
      have hdiff : g z - (u z) ^ 2 = -(2 * u z * r z) + (r z) ^ 2 := by dsimp only [g]; ring
      change |g z - (u z) ^ 2| ≤ 2 * (u z * |r z|) + (r z) ^ 2
      rw [hdiff]
      calc |-(2 * u z * r z) + (r z) ^ 2| ≤ |-(2 * u z * r z)| + |(r z) ^ 2| := abs_add_le _ _
        _ = 2 * (u z * |r z|) + (r z) ^ 2 := by
            rw [abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_nonneg (sqrtDensity_nonneg b z), abs_of_nonneg (sq_nonneg (r z))]; ring
    calc unifAvg (fun z => |g z - prodDensity b z|)
        ≤ unifAvg (fun z => 2 * (u z * |r z|) + (r z) ^ 2) := unifAvg_mono h1
      _ = 2 * unifAvg (fun z => u z * |r z|) + unifAvg (fun z => (r z) ^ 2) := by
          rw [unifAvg_add, unifAvg_mul_left]
  -- Bound E_unif (r²) by spectral Markov at x/2 (exponent x)
  have hr2_bound : unifAvg (fun z => (r z) ^ 2) ≤ Real.exp ((-1 + V / 2 + 3 * η) * x ^ 2) := by
    have hpars : unifAvg (fun z => (r z) ^ 2) =
        ∑ J : Finset I, (ρ (2 * (∑ i ∈ J, w i) - totalS w b)) ^ 2 * (walshCoeff u J) ^ 2 := by
      have : (fun z => (r z) ^ 2) = fun z => r z * r z := by ext z; ring
      rw [this, walsh_parseval]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [walshCoeff_spectralApplyReal]; ring
    rw [hpars]
    have hmarkov : ∀ J : Finset I,
        (ρ (2 * (∑ i ∈ J, w i) - totalS w b)) ^ 2 ≤
          Real.exp (-(1 - 2 * η) * x ^ 2) * Real.exp (x * (2 * (∑ i ∈ J, w i) - totalS w b)) := by
      intro J
      set k := 2 * (∑ i ∈ J, w i) - totalS w b
      by_cases hk : k < (1 - 2 * η) * x
      · rw [hρ_zero k hk, zero_pow (by norm_num : 2 ≠ 0)]; positivity
      · have hk' : (1 - 2 * η) * x ≤ k := not_lt.mp hk
        have h1 : (ρ k) ^ 2 ≤ 1 := by nlinarith [(hρ_bounds k).1, (hρ_bounds k).2]
        have h2 : (1 : ℝ) ≤ Real.exp (-(1 - 2 * η) * x ^ 2 + x * k) :=
          Real.one_le_exp (by nlinarith)
        rw [← Real.exp_add]; exact h1.trans h2
    have hmgf : ∑ J : Finset I, Real.exp (x * (2 * (∑ i ∈ J, w i) - totalS w b)) *
        (walshCoeff u J) ^ 2 ≤ Real.exp (V * x ^ 2 / 2 + 2 * V * H * x ^ 3) := by
      have htH : 4 * (x / 2) * H ≤ 1 := by
        have hc1 : x * H ≤ 1 / (24 * (1 + B)) := hxH.trans (min_le_left _ _)
        have h1B : (1 : ℝ) ≤ 1 + B := by linarith
        have : 1 / (24 * (1 + B)) ≤ 1 / 24 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      have h := spectral_mgf_le hw hb0 hb1 hH0 hV hH (t := x / 2) (by positivity) htH
      have heq : (fun J : Finset I => Real.exp (2 * (x / 2) * (2 * (∑ i ∈ J, w i) - totalS w b)) *
          (walshCoeff u J) ^ 2) =
          fun J => Real.exp (x * (2 * (∑ i ∈ J, w i) - totalS w b)) * (walshCoeff u J) ^ 2 := by
        ext J; congr 2; ring
      rw [heq] at h
      exact h.trans_eq (by congr 1; ring)
    calc ∑ J : Finset I, (ρ (2 * (∑ i ∈ J, w i) - totalS w b)) ^ 2 * (walshCoeff u J) ^ 2
        ≤ ∑ J : Finset I, (Real.exp (-(1 - 2 * η) * x ^ 2) *
            Real.exp (x * (2 * (∑ i ∈ J, w i) - totalS w b))) * (walshCoeff u J) ^ 2 :=
          Finset.sum_le_sum fun J _ => mul_le_mul_of_nonneg_right (hmarkov J) (sq_nonneg _)
      _ = Real.exp (-(1 - 2 * η) * x ^ 2) *
            ∑ J : Finset I, Real.exp (x * (2 * (∑ i ∈ J, w i) - totalS w b)) * (walshCoeff u J) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun J _ => by ring
      _ ≤ Real.exp (-(1 - 2 * η) * x ^ 2) * Real.exp (V * x ^ 2 / 2 + 2 * V * H * x ^ 3) :=
          mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
      _ = Real.exp ((-(1 - 2 * η) * x ^ 2) + (V * x ^ 2 / 2 + 2 * V * H * x ^ 3)) :=
          (Real.exp_add _ _).symm
      _ ≤ Real.exp ((-1 + V / 2 + 3 * η) * x ^ 2) := by
          refine Real.exp_le_exp.mpr ?_
          have hc2 : x * H ≤ η / (54 * (1 + B) ^ 3) := hxH.trans (min_le_right _ _)
          have h1B : (1 : ℝ) ≤ (1 + B) ^ 3 := one_le_pow₀ (by linarith)
          have hxh : 2 * (x * H) ≤ η := by
            have : η / (54 * (1 + B) ^ 3) ≤ η / 54 :=
              div_le_div_of_nonneg_left hη0.le (by norm_num) (by linarith)
            linarith
          have hcub : 2 * V * H * x ^ 3 ≤ η * x ^ 2 := by
            have : 2 * V * H * x ^ 3 = V * (2 * (x * H)) * x ^ 2 := by ring
            rw [this]
            have : V * (2 * (x * H)) ≤ 1 * η :=
              mul_le_mul hV1 hxh (by positivity) (by norm_num)
            nlinarith [sq_nonneg x]
          linarith
  -- Bound E_unif (u |r|) via Fourier inversion of ρ
  have hur_bound : unifAvg (fun z => u z * |r z|) ≤
      (B / Real.pi + 2) * Real.exp ((-1 + V / 2 + 3 * η) * x ^ 2) := by
    have hcont_φ_C : Continuous φ := by
      have hζ_cont : Continuous (fun ξ : ℝ => (x : ℂ) + ↑(2 * Real.pi * ξ) * Complex.I) := by
        fun_prop
      have hζ_ne : ∀ ξ : ℝ, (x : ℂ) + ↑(2 * Real.pi * ξ) * Complex.I ≠ 0 := fun ξ h => by
        have := congrArg Complex.re h; simp at this; linarith
      have hδC : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ_pos.ne'
      exact (Continuous.div (by fun_prop) hζ_cont hζ_ne).mul
        ((Continuous.div (by fun_prop) (hζ_cont.mul continuous_const)
          (fun ξ => mul_ne_zero (hζ_ne ξ) hδC)).pow m)
    have hcont_φ : Continuous (fun ξ : ℝ => ‖φ ξ‖) := hcont_φ_C.norm
    have hcont_sp : ∀ z : Cube I, Continuous (fun ξ : ℝ =>
        spectralApply w b (fun k =>
          Complex.exp (((x : ℂ) + ↑(2 * Real.pi * ξ) * Complex.I) * (k : ℂ))) z) := fun z => by
      unfold spectralApply
      exact continuous_finset_sum' _ _ fun J _ => by fun_prop
    -- Integrability of φ
    have hφ_int : Integrable (fun ξ : ℝ => ‖φ ξ‖) := by
      let M0 : ℝ := max (Real.exp (-(1 - 2 * η) * x ^ 2) / x)
        (Real.exp (-(1 - 2 * η) * x ^ 2) * (2 / (2 * Real.pi * δ)) ^ m / (2 * Real.pi))
      have hM0 : 0 ≤ M0 := le_trans (by positivity) (le_max_left _ _)
      have hdom : Integrable (fun ξ : ℝ => (2 * M0) * (1 + ξ ^ 2)⁻¹) :=
        integrable_inv_one_add_sq.const_mul (2 * M0)
      refine hdom.mono' hcont_φ.aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      by_cases hξ : |ξ| ≤ 1
      · have hsq : ξ ^ 2 ≤ 1 := by nlinarith [sq_abs ξ, abs_nonneg ξ]
        have h1 : ‖φ ξ‖ ≤ M0 := le_trans (hφ_unif ξ) (le_max_left _ _)
        have h2 : M0 ≤ (2 * M0) * (1 + ξ ^ 2)⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; nlinarith
        exact h1.trans h2
      · have hgt : 1 < |ξ| := not_le.mp hξ
        have hξ0 : ξ ≠ 0 := by intro h; subst h; simp at hgt; linarith
        have hdec : ‖φ ξ‖ ≤ Real.exp (-(1 - 2 * η) * x ^ 2) *
            (2 / (|2 * Real.pi * ξ| * δ)) ^ m / |2 * Real.pi * ξ| := hφ_decay ξ hξ0
        have habs : |2 * Real.pi * ξ| = 2 * Real.pi * |ξ| := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        have hdec2 : ‖φ ξ‖ ≤ Real.exp (-(1 - 2 * η) * x ^ 2) *
            (2 / (2 * Real.pi * |ξ| * δ)) ^ m / (2 * Real.pi * |ξ|) := by
          rwa [habs] at hdec
        have heq : Real.exp (-(1 - 2 * η) * x ^ 2) * (2 / (2 * Real.pi * |ξ| * δ)) ^ m / (2 * Real.pi * |ξ|) =
            Real.exp (-(1 - 2 * η) * x ^ 2) * (2 / (2 * Real.pi * δ)) ^ m / (2 * Real.pi) * |ξ|⁻¹ ^ (m + 1) := by
          have hpi0 : (2 * Real.pi) ≠ 0 := by positivity
          have hδ0 : δ ≠ 0 := hδ_pos.ne'
          have hξa : |ξ| ≠ 0 := (abs_pos.mpr hξ0).ne'
          rw [pow_succ, inv_pow, div_pow, div_pow, mul_pow, mul_pow, mul_pow]
          field_simp [hpi0, hδ0, hξa]; ring
        rw [heq] at hdec2
        have hpow : |ξ|⁻¹ ^ (m + 1) ≤ (ξ ^ 2)⁻¹ := by
          have h1 : |ξ|⁻¹ ^ (m + 1) ≤ |ξ|⁻¹ ^ 2 :=
            pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hgt.le) (by omega)
          have h2 : |ξ|⁻¹ ^ 2 = (ξ ^ 2)⁻¹ := by rw [inv_pow, sq_abs]
          exact h1.trans_eq h2
        have h1sq : (ξ ^ 2)⁻¹ ≤ 2 * (1 + ξ ^ 2)⁻¹ := by
          have hsq : 1 < ξ ^ 2 := by nlinarith [sq_abs ξ, abs_nonneg ξ]
          rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        calc ‖φ ξ‖ ≤ Real.exp (-(1 - 2 * η) * x ^ 2) * (2 / (2 * Real.pi * δ)) ^ m / (2 * Real.pi) *
              (2 * (1 + ξ ^ 2)⁻¹) :=
              hdec2.trans (mul_le_mul_of_nonneg_left (hpow.trans h1sq) (by positivity))
          _ ≤ M0 * (2 * (1 + ξ ^ 2)⁻¹) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
          _ = (2 * M0) * (1 + ξ ^ 2)⁻¹ := by ring
    -- Pointwise Fourier representation of r(z)
    have hr_int_eq : ∀ z : Cube I,
        (r z : ℂ) = ∫ ξ : ℝ, spectralApply w b (fun k =>
          Complex.exp (((x : ℂ) + ↑(2 * Real.pi * ξ) * Complex.I) * (k : ℂ))) z * φ ξ := by
      intro z
      have hterm : ∀ J : Finset I,
          ((ρ (2 * (∑ i ∈ J, w i) - totalS w b) * walshCoeff u J * walsh J z : ℝ) : ℂ) =
          ∫ ξ : ℝ, (Complex.exp (((x : ℂ) + ↑(2 * Real.pi * ξ) * Complex.I) *
            ((2 * (∑ i ∈ J, w i) - totalS w b : ℝ) : ℂ)) *
            ((walshCoeff u J * walsh J z : ℝ) : ℂ)) * φ ξ := by
        intro J
        have hk := hρ_inv (2 * (∑ i ∈ J, w i) - totalS w b)
        calc ((ρ (2 * (∑ i ∈ J, w i) - totalS w b) * walshCoeff u J * walsh J z : ℝ) : ℂ)
            = ((walshCoeff u J * walsh J z : ℝ) : ℂ) * (ρ (2 * (∑ i ∈ J, w i) - totalS w b) : ℂ) := by
                push_cast; ring
          _ = ((walshCoeff u J * walsh J z : ℝ) : ℂ) *
                ∫ ξ : ℝ, Complex.exp (((x : ℂ) + ↑(2 * Real.pi * ξ) * Complex.I) *
                  ((2 * (∑ i ∈ J, w i) - totalS w b : ℝ) : ℂ)) * φ ξ := by rw [hk]
          _ = ∫ ξ : ℝ, (Complex.exp (((x : ℂ) + ↑(2 * Real.pi * ξ) * Complex.I) *
                ((2 * (∑ i ∈ J, w i) - totalS w b : ℝ) : ℂ)) *
                ((walshCoeff u J * walsh J z : ℝ) : ℂ)) * φ ξ := by
                rw [← MeasureTheory.integral_const_mul]; congr 1; ext ξ; ring
      have hint_J : ∀ J : Finset I,
          Integrable (fun ξ : ℝ =>
            (Complex.exp (((x : ℂ) + ↑(2 * Real.pi * ξ) * Complex.I) *
              ((2 * (∑ i ∈ J, w i) - totalS w b : ℝ) : ℂ)) *
              ((walshCoeff u J * walsh J z : ℝ) : ℂ)) * φ ξ) := by
        intro J
        set k := 2 * (∑ i ∈ J, w i) - totalS w b
        refine (hφ_int.const_mul (Real.exp (x * k) * |walshCoeff u J * walsh J z|)).mono'
          ((Continuous.mul (by fun_prop) hcont_φ_C).aestronglyMeasurable) (ae_of_all _ fun ξ => ?_)
        rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
        have hre : (((x : ℂ) + ↑(2 * Real.pi * ξ) * Complex.I) * (k : ℂ)).re = x * k := by simp
        rw [hre]
      dsimp only [r, spectralApplyReal, spectralApply]
      rw [Complex.ofReal_sum, Finset.sum_congr rfl fun J _ => hterm J,
        (integral_finset_sum_eq Finset.univ _ fun J _ => hint_J J).2]
      congr 1; ext ξ; rw [Finset.sum_mul]
    -- Uniform bound on E_unif[u * ‖e^{(x+2πiξ)K} u‖] for all ξ (via Cauchy-Schwarz)
    have hCS : ∀ ξ : ℝ,
        unifAvg (fun z => u z * ‖spectralApply w b (fun k =>
          Complex.exp (((x : ℂ) + ↑(2 * Real.pi * ξ) * Complex.I) * (k : ℂ))) z‖) ≤
        Real.exp (2 * x ^ 2) := by
      intro ξ
      let F : Cube I → ℂ := spectralApply w b (fun k =>
        Complex.exp (((x : ℂ) + ↑(2 * Real.pi * ξ) * Complex.I) * (k : ℂ)))
      have hcs : unifAvg (fun z => u z * ‖F z‖) ≤
          Real.sqrt (unifAvg (fun z => (u z) ^ 2)) * Real.sqrt (unifAvg (fun z => ‖F z‖ ^ 2)) := by
        have h1 : (unifAvg (fun z => u z * ‖F z‖)) ^ 2 ≤
            unifAvg (fun z => (u z) ^ 2) * unifAvg (fun z => ‖F z‖ ^ 2) := by
          unfold unifAvg
          simp only [smul_eq_mul]
          have hsum := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Cube I))
            (fun z => u z) (fun z => ‖F z‖)
          have hpos : (0 : ℝ) < Fintype.card (Cube I) := card_cube_pos I
          calc ((Fintype.card (Cube I) : ℝ)⁻¹ * ∑ z, u z * ‖F z‖) ^ 2
              = ((Fintype.card (Cube I) : ℝ)⁻¹) ^ 2 * (∑ z, u z * ‖F z‖) ^ 2 := by ring
            _ ≤ ((Fintype.card (Cube I) : ℝ)⁻¹) ^ 2 * ((∑ z, (u z) ^ 2) * ∑ z, ‖F z‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hsum (by positivity)
            _ = ((Fintype.card (Cube I) : ℝ)⁻¹ * ∑ z, (u z) ^ 2) *
                ((Fintype.card (Cube I) : ℝ)⁻¹ * ∑ z, ‖F z‖ ^ 2) := by ring
        rw [← Real.sqrt_mul (unifAvg_nonneg fun z => sq_nonneg _)]
        exact (Real.le_sqrt_of_sq_le h1)
      have hu2 : unifAvg (fun z => (u z) ^ 2) = 1 := by
        simp_rw [show ∀ z, (u z) ^ 2 = prodDensity b z from sqrtDensity_sq hb_abs]
        exact unifAvg_prodDensity b
      have hF2 : unifAvg (fun z => ‖F z‖ ^ 2) =
          ∑ J : Finset I, Real.exp (2 * x * (2 * (∑ i ∈ J, w i) - totalS w b)) *
            (walshCoeff u J) ^ 2 := by
        have hRe : unifAvg (fun z => (F z).re ^ 2) =
            ∑ J : Finset I, (Complex.exp (((x : ℂ) + ↑(2 * Real.pi * ξ) * Complex.I) *
              ((2 * (∑ i ∈ J, w i) - totalS w b : ℝ) : ℂ))).re ^ 2 * (walshCoeff u J) ^ 2 := by
          have heq : (fun z => (F z).re) =
              spectralApplyReal w b (fun k => (Complex.exp (((x : ℂ) + ↑(2 * Real.pi * ξ) * Complex.I) * (k : ℂ))).re) := by
            ext z; dsimp only [F, spectralApply, spectralApplyReal]
            change Complex.reAddGroupHom (∑ J, _) = _
            rw [map_sum]
            refine Finset.sum_congr rfl fun J _ => by simp [Complex.mul_re]; ring
          have hsq : unifAvg (fun z => (F z).re ^ 2) = unifAvg (fun z => (F z).re * (F z).re) := by
            congr 1; ext z; ring
          rw [hsq, walsh_parseval]
          refine Finset.sum_congr rfl fun J _ => by
            rw [heq, walshCoeff_spectralApplyReal]; ring
        have hIm : unifAvg (fun z => (F z).im ^ 2) =
            ∑ J : Finset I, (Complex.exp (((x : ℂ) + ↑(2 * Real.pi * ξ) * Complex.I) *
              ((2 * (∑ i ∈ J, w i) - totalS w b : ℝ) : ℂ))).im ^ 2 * (walshCoeff u J) ^ 2 := by
          have heq : (fun z => (F z).im) =
              spectralApplyReal w b (fun k => (Complex.exp (((x : ℂ) + ↑(2 * Real.pi * ξ) * Complex.I) * (k : ℂ))).im) := by
            ext z; dsimp only [F, spectralApply, spectralApplyReal]
            change Complex.imAddGroupHom (∑ J, _) = _
            rw [map_sum]
            refine Finset.sum_congr rfl fun J _ => by simp [Complex.mul_im]; ring
          have hsq : unifAvg (fun z => (F z).im ^ 2) = unifAvg (fun z => (F z).im * (F z).im) := by
            congr 1; ext z; ring
          rw [hsq, walsh_parseval]
          refine Finset.sum_congr rfl fun J _ => by
            rw [heq, walshCoeff_spectralApplyReal]; ring
        have hsum : (fun z => ‖F z‖ ^ 2) = fun z => (F z).re ^ 2 + (F z).im ^ 2 := by
          ext z; rw [Complex.sq_norm, Complex.normSq_apply]; ring
        rw [hsum, unifAvg_add, hRe, hIm, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun J _ => ?_
        have hnorm2 : (Complex.exp (((x : ℂ) + ↑(2 * Real.pi * ξ) * Complex.I) *
            ((2 * (∑ i ∈ J, w i) - totalS w b : ℝ) : ℂ))).re ^ 2 +
            (Complex.exp (((x : ℂ) + ↑(2 * Real.pi * ξ) * Complex.I) *
            ((2 * (∑ i ∈ J, w i) - totalS w b : ℝ) : ℂ))).im ^ 2 =
            Real.exp (2 * x * (2 * (∑ i ∈ J, w i) - totalS w b)) := by
          have h1 : ‖Complex.exp (((x : ℂ) + ↑(2 * Real.pi * ξ) * Complex.I) *
              ((2 * (∑ i ∈ J, w i) - totalS w b : ℝ) : ℂ))‖ ^ 2 =
              (Complex.exp (((x : ℂ) + ↑(2 * Real.pi * ξ) * Complex.I) *
                ((2 * (∑ i ∈ J, w i) - totalS w b : ℝ) : ℂ))).re ^ 2 +
              (Complex.exp (((x : ℂ) + ↑(2 * Real.pi * ξ) * Complex.I) *
                ((2 * (∑ i ∈ J, w i) - totalS w b : ℝ) : ℂ))).im ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]; ring
          rw [← h1, Complex.norm_exp, ← Real.exp_nat_mul]
          congr 1; simp; ring
        calc (Complex.exp (((x : ℂ) + ↑(2 * Real.pi * ξ) * Complex.I) *
                ((2 * (∑ i ∈ J, w i) - totalS w b : ℝ) : ℂ))).re ^ 2 * (walshCoeff u J) ^ 2 +
              (Complex.exp (((x : ℂ) + ↑(2 * Real.pi * ξ) * Complex.I) *
                ((2 * (∑ i ∈ J, w i) - totalS w b : ℝ) : ℂ))).im ^ 2 * (walshCoeff u J) ^ 2
            = ((Complex.exp (((x : ℂ) + ↑(2 * Real.pi * ξ) * Complex.I) *
                  ((2 * (∑ i ∈ J, w i) - totalS w b : ℝ) : ℂ))).re ^ 2 +
               (Complex.exp (((x : ℂ) + ↑(2 * Real.pi * ξ) * Complex.I) *
                  ((2 * (∑ i ∈ J, w i) - totalS w b : ℝ) : ℂ))).im ^ 2) * (walshCoeff u J) ^ 2 := by ring
          _ = Real.exp (2 * x * (2 * (∑ i ∈ J, w i) - totalS w b)) * (walshCoeff u J) ^ 2 := by rw [hnorm2]
      have htH8 : 8 * x * H ≤ 1 := by
        have hc1 : x * H ≤ 1 / (24 * (1 + B)) := hxH.trans (min_le_left _ _)
        have h1B : (1 : ℝ) ≤ 1 + B := by linarith
        have : 1 / (24 * (1 + B)) ≤ 1 / 24 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      have hmgf := spectral_mgf_le hw hb0 hb1 hH0 hV hH hx_pos.le (by linarith)
      have h4 : 2 * V * x ^ 2 + 16 * V * H * x ^ 3 ≤ 4 * x ^ 2 := by
        have h1 : 16 * V * H * x ^ 3 = 2 * V * (8 * x * H) * x ^ 2 := by ring
        have h2 : 2 * V * (8 * x * H) ≤ 2 := by nlinarith
        nlinarith [sq_nonneg x]
      have hF2_le : unifAvg (fun z => ‖F z‖ ^ 2) ≤ Real.exp (4 * x ^ 2) := by
        rw [hF2]; exact hmgf.trans (Real.exp_le_exp.mpr h4)
      calc unifAvg (fun z => u z * ‖F z‖)
          ≤ Real.sqrt 1 * Real.sqrt (Real.exp (4 * x ^ 2)) := by
            rw [hu2] at hcs; exact hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hF2_le) (by positivity))
        _ = Real.exp (2 * x ^ 2) := by
            rw [Real.sqrt_one, one_mul, ← Real.exp_half]; congr 1; ring
    -- Swap unifAvg and ∫_ξ, then split at |2π ξ| ≤ B x
    let G : ℝ → ℝ := fun ξ =>
      unifAvg (fun z => u z * ‖spectralApply w b (fun k =>
        Complex.exp (((x : ℂ) + ↑(2 * Real.pi * ξ) * Complex.I) * (k : ℂ))) z‖) * ‖φ ξ‖
    have hG_int : Integrable G := by
      have hcont_G : Continuous G := by
        dsimp only [G]
        have hcont_avg : Continuous (fun ξ : ℝ =>
            unifAvg (fun z => u z * ‖spectralApply w b (fun k =>
              Complex.exp (((x : ℂ) + ↑(2 * Real.pi * ξ) * Complex.I) * (k : ℂ))) z‖)) := by
          unfold unifAvg
          simp only [smul_eq_mul]
          exact continuous_const.mul
            (continuous_finset_sum' Finset.univ
              (fun z ξ => u z * ‖spectralApply w b (fun k =>
                Complex.exp (((x : ℂ) + ↑(2 * Real.pi * ξ) * Complex.I) * (k : ℂ))) z‖)
              fun z _ => continuous_const.mul (hcont_sp z).norm)
        exact hcont_avg.mul hcont_φ
      refine (hφ_int.const_mul (Real.exp (2 * x ^ 2))).mono' hcont_G.aestronglyMeasurable
        (ae_of_all _ fun ξ => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (unifAvg_nonneg fun z =>
        mul_nonneg (sqrtDensity_nonneg b z) (norm_nonneg _)) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hCS ξ) (norm_nonneg _)
    have hstep1 : unifAvg (fun z => u z * |r z|) ≤ ∫ ξ : ℝ, G ξ := by
      have hpt : ∀ z : Cube I, u z * |r z| ≤
          ∫ ξ : ℝ, u z * ‖spectralApply w b (fun k =>
            Complex.exp (((x : ℂ) + ↑(2 * Real.pi * ξ) * Complex.I) * (k : ℂ))) z‖ * ‖φ ξ‖ := by
        intro z
        have h1 : |r z| = ‖(r z : ℂ)‖ := (Complex.norm_real _).symm
        rw [h1, hr_int_eq z]
        calc u z * ‖∫ ξ : ℝ, spectralApply w b (fun k =>
              Complex.exp (((x : ℂ) + ↑(2 * Real.pi * ξ) * Complex.I) * (k : ℂ))) z * φ ξ‖
            ≤ u z * ∫ ξ : ℝ, ‖spectralApply w b (fun k =>
              Complex.exp (((x : ℂ) + ↑(2 * Real.pi * ξ) * Complex.I) * (k : ℂ))) z * φ ξ‖ :=
              mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (sqrtDensity_nonneg b z)
          _ = ∫ ξ : ℝ, u z * ‖spectralApply w b (fun k =>
              Complex.exp (((x : ℂ) + ↑(2 * Real.pi * ξ) * Complex.I) * (k : ℂ))) z‖ * ‖φ ξ‖ := by
              rw [← integral_const_mul]; congr 1; ext ξ; rw [norm_mul]; ring
      have hint_z : ∀ z : Cube I, Integrable (fun ξ : ℝ =>
          u z * ‖spectralApply w b (fun k =>
            Complex.exp (((x : ℂ) + ↑(2 * Real.pi * ξ) * Complex.I) * (k : ℂ))) z‖ * ‖φ ξ‖) := by
        intro z
        have hbound_z : ∀ ξ : ℝ, ‖spectralApply w b (fun k =>
            Complex.exp (((x : ℂ) + ↑(2 * Real.pi * ξ) * Complex.I) * (k : ℂ))) z‖ ≤
            ∑ J : Finset I, Real.exp (x * (2 * (∑ i ∈ J, w i) - totalS w b)) * |walshCoeff u J| := by
          intro ξ
          unfold spectralApply
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun J _ => ?_)
          rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_walsh, mul_one]
          have hre : (((x : ℂ) + ↑(2 * Real.pi * ξ) * Complex.I) *
              ((2 * (∑ i ∈ J, w i) - totalS w b : ℝ) : ℂ)).re =
              x * (2 * (∑ i ∈ J, w i) - totalS w b) := by simp
          rw [hre]
        let Mz : ℝ := u z * ∑ J : Finset I, Real.exp (x * (2 * (∑ i ∈ J, w i) - totalS w b)) * |walshCoeff u J|
        refine (hφ_int.const_mul Mz).mono'
          ((continuous_const.mul (hcont_sp z).norm).mul hcont_φ).aestronglyMeasurable
          (ae_of_all _ fun ξ => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sqrtDensity_nonneg b z) (norm_nonneg _)) (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hbound_z ξ) (sqrtDensity_nonneg b z)) (norm_nonneg _)
      calc unifAvg (fun z => u z * |r z|)
          ≤ unifAvg (fun z => ∫ ξ : ℝ, u z * ‖spectralApply w b (fun k =>
              Complex.exp (((x : ℂ) + ↑(2 * Real.pi * ξ) * Complex.I) * (k : ℂ))) z‖ * ‖φ ξ‖) :=
            unifAvg_mono hpt
        _ = ∫ ξ : ℝ, G ξ := by
            unfold unifAvg
            simp only [smul_eq_mul]
            rw [(integral_finset_sum_eq Finset.univ _ fun z _ => hint_z z).2, ← integral_const_mul]
            congr 1; ext ξ; dsimp only [G]; unfold unifAvg
            simp only [smul_eq_mul, Finset.sum_mul, mul_assoc]
    -- Split ∫ G into |2π ξ| ≤ B x and |2π ξ| > B x
    let R_cut : ℝ := B * x / (2 * Real.pi)
    have hR_pos : 0 < R_cut := by dsimp only [R_cut]; positivity
    rw [← integral_add_compl (s := Set.Icc (-R_cut) R_cut) measurableSet_Icc hG_int] at hstep1
    -- Inner part: |ξ| ≤ R_cut ↔ |2π ξ| ≤ B x
    have hinner : ∫ ξ in Set.Icc (-R_cut) R_cut, G ξ ≤
        (B / Real.pi) * Real.exp ((-1 + V / 2 + 3 * η) * x ^ 2) := by
      have hpt_in : ∀ ξ ∈ Set.Icc (-R_cut) R_cut,
          G ξ ≤ Real.exp ((-1 + V / 2 + 3 * η) * x ^ 2) / x := by
        intro ξ hξ
        have habs_y : |2 * Real.pi * ξ| ≤ B * x := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
          have hξ_abs : |ξ| ≤ R_cut := abs_le.mpr hξ
          calc 2 * Real.pi * |ξ| ≤ 2 * Real.pi * R_cut :=
                mul_le_mul_of_nonneg_left hξ_abs (by positivity)
            _ = B * x := by dsimp only [R_cut]; field_simp [Real.pi_pos.ne']
        let ζ : ℂ := (x : ℂ) + ↑(2 * Real.pi * ξ) * Complex.I
        have hζ_norm : ‖ζ‖ ≤ (1 + B) * x := by
          calc ‖ζ‖ ≤ ‖(x : ℂ)‖ + ‖↑(2 * Real.pi * ξ) * Complex.I‖ := norm_add_le _ _
            _ = x + |2 * Real.pi * ξ| := by
                rw [Complex.norm_real, Real.norm_of_nonneg hx_pos.le, norm_mul, Complex.norm_I,
                  mul_one, Complex.norm_real, Real.norm_eq_abs]
            _ ≤ x + B * x := by linarith
            _ = (1 + B) * x := by ring
        have hζH : ‖ζ‖ * H ≤ 1 / 24 := by
          have hc1 : x * H ≤ 1 / (24 * (1 + B)) := hxH.trans (min_le_left _ _)
          calc ‖ζ‖ * H ≤ ((1 + B) * x) * H := mul_le_mul_of_nonneg_right hζ_norm hH0
            _ = (1 + B) * (x * H) := by ring
            _ ≤ (1 + B) * (1 / (24 * (1 + B))) := mul_le_mul_of_nonneg_left hc1 (by positivity)
            _ = 1 / 24 := by field_simp [(by positivity : (1 + B) ≠ 0)]
        have h_expK := unifAvg_u_mul_norm_expK_le hw hb0 hb1 hH0 hV hH hζH
        have hre_ζ : ζ.re = x := by simp [ζ]
        rw [hre_ζ] at h_expK
        have h54 : 54 * V * H * ‖ζ‖ ^ 3 ≤ η * x ^ 2 := by
          have hc2 : x * H ≤ η / (54 * (1 + B) ^ 3) := hxH.trans (min_le_right _ _)
          have hcub : ‖ζ‖ ^ 3 ≤ (1 + B) ^ 3 * x ^ 3 := by
            have := pow_le_pow_left₀ (norm_nonneg _) hζ_norm 3
            simpa [mul_pow] using this
          calc 54 * V * H * ‖ζ‖ ^ 3
              ≤ 54 * 1 * H * ((1 + B) ^ 3 * x ^ 3) := by
                have : 54 * V * H ≤ 54 * 1 * H := by nlinarith
                exact mul_le_mul this hcub (by positivity) (by positivity)
            _ = 54 * (1 + B) ^ 3 * (x * H) * x ^ 2 := by ring
            _ ≤ 54 * (1 + B) ^ 3 * (η / (54 * (1 + B) ^ 3)) * x ^ 2 := by
                refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc2 (by positivity)) (sq_nonneg _)
            _ = η * x ^ 2 := by field_simp [(by positivity : (1 + B) ≠ 0)]
        have h1 : unifAvg (fun z => u z * ‖spectralApply w b (fun k =>
            Complex.exp (ζ * (k : ℂ))) z‖) ≤ Real.exp ((V / 2 + η) * x ^ 2) := by
          refine h_expK.trans (Real.exp_le_exp.mpr ?_)
          linarith
        calc G ξ ≤ Real.exp ((V / 2 + η) * x ^ 2) * (Real.exp (-(1 - 2 * η) * x ^ 2) / x) :=
              mul_le_mul h1 (hφ_unif ξ) (norm_nonneg _) (Real.exp_pos _).le
          _ = Real.exp ((-1 + V / 2 + 3 * η) * x ^ 2) / x := by
              rw [mul_div_assoc', ← Real.exp_add]; congr 2; ring
      calc ∫ ξ in Set.Icc (-R_cut) R_cut, G ξ
          ≤ ∫ _ in Set.Icc (-R_cut) R_cut, (Real.exp ((-1 + V / 2 + 3 * η) * x ^ 2) / x) :=
            setIntegral_mono_on hG_int.integrableOn (integrableOn_const (hs := measure_Icc_lt_top.ne))
              measurableSet_Icc hpt_in
        _ = (2 * R_cut) * (Real.exp ((-1 + V / 2 + 3 * η) * x ^ 2) / x) := by
            rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def,
              Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
        _ = (B / Real.pi) * Real.exp ((-1 + V / 2 + 3 * η) * x ^ 2) := by
            dsimp only [R_cut]; field_simp [Real.pi_pos.ne', hx_pos.ne']
    -- Outer part: |ξ| > R_cut ↔ |2π ξ| > B x
    have houter : ∫ ξ in (Set.Icc (-R_cut) R_cut)ᶜ, G ξ ≤
        2 * Real.exp ((-1 + V / 2 + 3 * η) * x ^ 2) := by
      have hcompl : (Set.Icc (-R_cut) R_cut)ᶜ = Set.Iio (-R_cut) ∪ Set.Ioi R_cut := by
        ext ξ
        simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
        constructor
        · intro h
          by_cases h1 : -R_cut ≤ ξ
          · exact Or.inr (not_le.mp fun h2 => h ⟨h1, h2⟩)
          · exact Or.inl (not_le.mp h1)
        · rintro (h1 | h2) ⟨ha, hb⟩ <;> linarith
      -- Bound G ξ on |ξ| > R_cut by exp(2 x² - (1 - 2 η) x²) * (2 / (2π |ξ| δ))^m / (2π |ξ|)
      have hdecay_G : ∀ ξ : ℝ, R_cut < |ξ| →
          G ξ ≤ Real.exp (-(1 - 2 * η) * x ^ 2 + 2 * x ^ 2) *
            ((2 / (2 * Real.pi * δ)) ^ m / (2 * Real.pi)) * |ξ| ^ (-(m + 1 : ℤ)) := by
        intro ξ hξ
        have hξ0 : ξ ≠ 0 := by intro h; subst h; simp at hξ; linarith
        have hdec := hφ_decay ξ hξ0
        have habs : |2 * Real.pi * ξ| = 2 * Real.pi * |ξ| := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        rw [habs] at hdec
        calc G ξ ≤ Real.exp (2 * x ^ 2) *
              (Real.exp (-(1 - 2 * η) * x ^ 2) * (2 / (2 * Real.pi * |ξ| * δ)) ^ m / (2 * Real.pi * |ξ|)) :=
              mul_le_mul (hCS ξ) hdec (norm_nonneg _) (Real.exp_pos _).le
          _ = Real.exp (-(1 - 2 * η) * x ^ 2 + 2 * x ^ 2) *
              ((2 / (2 * Real.pi * δ)) ^ m / (2 * Real.pi)) * |ξ| ^ (-(m + 1 : ℤ)) := by
              have hexp_eq : (-(m + 1 : ℤ)) = -((m + 1 : ℕ) : ℤ) := by push_cast; ring
              rw [Real.exp_add, hexp_eq, zpow_neg, zpow_natCast, pow_succ]
              have hpi0 : (2 * Real.pi) ≠ 0 := by positivity
              have hδ0 : δ ≠ 0 := hδ_pos.ne'
              have hξa : |ξ| ≠ 0 := (abs_pos.mpr hξ0).ne'
              rw [div_pow, div_pow, mul_pow, mul_pow, mul_pow]
              field_simp [hpi0, hδ0, hξa]; ring
      -- Compute ∫_{R_cut}^∞ ξ^{-(m+1)} dξ = R_cut^{-m} / m
      obtain ⟨hint_pow, hval_pow⟩ := integral_Ioi_zpow_neg_succ hR_pos hm1
      have hpos_int : ∫ ξ in Set.Ioi R_cut, G ξ ≤
          Real.exp (-(1 - 2 * η) * x ^ 2 + 2 * x ^ 2) *
            ((2 / (2 * Real.pi * δ)) ^ m / (2 * Real.pi)) * (R_cut ^ (-(m : ℤ)) / m) := by
        calc ∫ ξ in Set.Ioi R_cut, G ξ
            ≤ ∫ ξ in Set.Ioi R_cut, Real.exp (-(1 - 2 * η) * x ^ 2 + 2 * x ^ 2) *
                ((2 / (2 * Real.pi * δ)) ^ m / (2 * Real.pi)) * ξ ^ (-(m + 1 : ℤ)) := by
              refine setIntegral_mono_on hG_int.integrableOn (hint_pow.const_mul _) measurableSet_Ioi
                fun ξ hξ => ?_
              have habs : |ξ| = ξ := abs_of_pos (lt_trans hR_pos hξ)
              have h1 := hdecay_G ξ (by rwa [habs])
              rwa [habs] at h1
          _ = Real.exp (-(1 - 2 * η) * x ^ 2 + 2 * x ^ 2) *
                ((2 / (2 * Real.pi * δ)) ^ m / (2 * Real.pi)) *
                ∫ ξ in Set.Ioi R_cut, ξ ^ (-(m + 1 : ℤ)) := integral_const_mul _ _
          _ = _ := by rw [hval_pow]
      have hneg_int : ∫ ξ in Set.Iio (-R_cut), G ξ ≤
          Real.exp (-(1 - 2 * η) * x ^ 2 + 2 * x ^ 2) *
            ((2 / (2 * Real.pi * δ)) ^ m / (2 * Real.pi)) * (R_cut ^ (-(m : ℤ)) / m) := by
        have hsub : ∫ ξ in Set.Iio (-R_cut), G ξ = ∫ ξ in Set.Ioi R_cut, G (-ξ) := by
          rw [← MeasureTheory.integral_indicator measurableSet_Iio,
            ← MeasureTheory.integral_indicator measurableSet_Ioi,
            ← MeasureTheory.integral_neg_eq_self]
          congr 1; ext ξ
          by_cases hξ : ξ ∈ Set.Ioi R_cut
          · have hn : -ξ ∈ Set.Iio (-R_cut) := by simpa using hξ
            rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hn]
          · have hn : -ξ ∉ Set.Iio (-R_cut) := by simpa using hξ
            rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem hn]
        rw [hsub]
        have hG_neg_int : IntegrableOn (fun ξ => G (-ξ)) (Set.Ioi R_cut) := by
          exact (hG_int.comp_neg).integrableOn
        calc ∫ ξ in Set.Ioi R_cut, G (-ξ)
            ≤ ∫ ξ in Set.Ioi R_cut, Real.exp (-(1 - 2 * η) * x ^ 2 + 2 * x ^ 2) *
                ((2 / (2 * Real.pi * δ)) ^ m / (2 * Real.pi)) * ξ ^ (-(m + 1 : ℤ)) := by
              refine setIntegral_mono_on hG_neg_int (hint_pow.const_mul _) measurableSet_Ioi
                fun ξ hξ => ?_
              have habs : |-ξ| = ξ := by rw [abs_neg, abs_of_pos (lt_trans hR_pos hξ)]
              have h1 := hdecay_G (-ξ) (by rwa [habs])
              rwa [habs] at h1
          _ = Real.exp (-(1 - 2 * η) * x ^ 2 + 2 * x ^ 2) *
                ((2 / (2 * Real.pi * δ)) ^ m / (2 * Real.pi)) * (R_cut ^ (-(m : ℤ)) / m) := by
              rw [integral_const_mul, hval_pow]
      have hdisj : Disjoint (Set.Iio (-R_cut)) (Set.Ioi R_cut) := by
        rw [Set.disjoint_left]; intro ξ h1 h2; simp at h1 h2; linarith
      rw [hcompl, setIntegral_union hdisj measurableSet_Ioi hG_int.integrableOn hG_int.integrableOn]
      -- Simplify the ratio (2 / (2π δ R_cut))^m = (2 m / (B η x²))^m ≤ (4 / (B η))^m = e^{-4 m} ≤ e^{-4 x²}
      have hratio : (2 / (2 * Real.pi * δ)) ^ m * R_cut ^ (-(m : ℤ)) ≤ Real.exp (-4 * x ^ 2) := by
        rw [zpow_neg, zpow_natCast, ← inv_pow, ← mul_pow]
        have hbase : 2 / (2 * Real.pi * δ) * R_cut⁻¹ ≤ Real.exp (-4) := by
          have heq : 2 / (2 * Real.pi * δ) * R_cut⁻¹ = 2 * (m : ℝ) / (B * η * x ^ 2) := by
            dsimp only [δ, R_cut]
            have hpi0 : Real.pi ≠ 0 := Real.pi_pos.ne'
            have hB0 : B ≠ 0 := hB_pos.ne'
            have hη0' : η ≠ 0 := hη0.ne'
            have hx0 : x ≠ 0 := hx_pos.ne'
            have hm0 : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
            field_simp [hpi0, hB0, hη0', hx0, hm0]
          rw [heq]
          have hBη : B * η = 4 * Real.exp 4 := by dsimp only [B]; field_simp [hη0.ne']
          rw [hBη]
          have hm2x : (m : ℝ) ≤ 2 * x ^ 2 := by nlinarith
          calc 2 * (m : ℝ) / (4 * Real.exp 4 * x ^ 2)
              ≤ 2 * (2 * x ^ 2) / (4 * Real.exp 4 * x ^ 2) :=
                div_le_div_of_nonneg_right (by linarith) (by positivity)
            _ = (Real.exp 4)⁻¹ := by field_simp [(Real.exp_pos 4).ne', hx_pos.ne']; ring
            _ = Real.exp (-4) := (Real.exp_neg 4).symm
        calc (2 / (2 * Real.pi * δ) * R_cut⁻¹) ^ m
            ≤ (Real.exp (-4)) ^ m := pow_le_pow_left₀ (by positivity) hbase m
          _ = Real.exp (-(4 : ℝ) * m) := by rw [← Real.exp_nat_mul]; ring_nf
          _ ≤ Real.exp (-4 * x ^ 2) := Real.exp_le_exp.mpr (by linarith)
      have hfactor_le : 2 * (Real.exp (-(1 - 2 * η) * x ^ 2 + 2 * x ^ 2) *
          ((2 / (2 * Real.pi * δ)) ^ m / (2 * Real.pi)) * (R_cut ^ (-(m : ℤ)) / m)) ≤
          2 * Real.exp ((-1 + V / 2 + 3 * η) * x ^ 2) := by
        have hpi_m : (2 * Real.pi * m)⁻¹ ≤ 1 := by
          have : (1 : ℝ) ≤ 2 * Real.pi * m := by
            have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
            nlinarith [Real.two_le_pi]
          exact inv_le_one_of_one_le₀ this
        calc 2 * (Real.exp (-(1 - 2 * η) * x ^ 2 + 2 * x ^ 2) *
              ((2 / (2 * Real.pi * δ)) ^ m / (2 * Real.pi)) * (R_cut ^ (-(m : ℤ)) / m))
            = 2 * (2 * Real.pi * m)⁻¹ * Real.exp (-(1 - 2 * η) * x ^ 2 + 2 * x ^ 2) *
                ((2 / (2 * Real.pi * δ)) ^ m * R_cut ^ (-(m : ℤ))) := by ring
          _ ≤ 2 * 1 * Real.exp (-(1 - 2 * η) * x ^ 2 + 2 * x ^ 2) * Real.exp (-4 * x ^ 2) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpi_m (by norm_num)) (Real.exp_pos _).le)
                hratio (by positivity) (by positivity)
          _ = 2 * Real.exp (-(1 - 2 * η) * x ^ 2 + 2 * x ^ 2 + -4 * x ^ 2) := by
              rw [mul_one, mul_assoc, ← Real.exp_add]
          _ ≤ 2 * Real.exp ((-1 + V / 2 + 3 * η) * x ^ 2) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
              nlinarith [sq_nonneg x]
      linarith
    linarith
  -- Combine into unnormalized L₁ bound, then normalize g to a probability density
  have hL1_bound : unifAvg (fun z => |g z - prodDensity b z|) ≤
      (2 * (B / Real.pi + 2) + 1) * Real.exp ((-1 + V / 2 + 3 * η) * x ^ 2) := by
    calc unifAvg (fun z => |g z - prodDensity b z|)
        ≤ 2 * ((B / Real.pi + 2) * Real.exp ((-1 + V / 2 + 3 * η) * x ^ 2)) +
            Real.exp ((-1 + V / 2 + 3 * η) * x ^ 2) := by linarith
      _ = (2 * (B / Real.pi + 2) + 1) * Real.exp ((-1 + V / 2 + 3 * η) * x ^ 2) := by ring
  have hg_nonneg : ∀ z, 0 ≤ g z := fun z => sq_nonneg _
  by_cases hg_pos : 0 < unifAvg g
  · let g_norm : Cube I → ℝ := fun z => (unifAvg g)⁻¹ * g z
    have hfeas : Feasible .prob w (totalS w b + (1 - η) * x) g_norm := by
      refine ⟨?_, fun z => mul_nonneg (inv_nonneg.mpr hg_pos.le) (hg_nonneg z), ?_⟩
      · intro J hJ
        unfold walshCoeff g_norm
        have : (fun z => (unifAvg g)⁻¹ * g z * walsh J z) =
            fun z => (unifAvg g)⁻¹ * (g z * walsh J z) := by ext z; ring
        rw [this, unifAvg_mul_left]
        change (unifAvg g)⁻¹ * walshCoeff g J = 0
        rw [hdeg_g J hJ, mul_zero]
      · dsimp only [g_norm]
        rw [unifAvg_mul_left, inv_mul_cancel₀ hg_pos.ne']
    calc approxError .prob w b (totalS w b + (1 - η) * x)
        ≤ unifAvg (fun z => |g_norm z - prodDensity b z|) := approxError_le_of_feasible hfeas
      _ ≤ 2 * unifAvg (fun z => |g z - prodDensity b z|) :=
          l1_normalize_le hg_nonneg (unifAvg_prodDensity b) hg_pos
      _ ≤ 2 * ((2 * (B / Real.pi + 2) + 1) * Real.exp ((-1 + V / 2 + 3 * η) * x ^ 2)) :=
          mul_le_mul_of_nonneg_left hL1_bound (by norm_num)
      _ = C * Real.exp ((-1 + V / 2 + 3 * η) * x ^ 2) := by dsimp only [C]; ring
  · -- If unifAvg g = 0, then g = 0 everywhere, so unifAvg |g - μ| = 1, and constant 1 has error ≤ 2
    have hg_zero : unifAvg g = 0 := le_antisymm (not_lt.mp hg_pos) (unifAvg_nonneg hg_nonneg)
    have h1_le : (1 : ℝ) ≤ unifAvg (fun z => |g z - prodDensity b z|) := by
      have hdiff : 1 = unifAvg (fun z => prodDensity b z - g z) := by
        rw [unifAvg_sub, unifAvg_prodDensity, hg_zero, sub_zero]
      calc (1 : ℝ) = |unifAvg (fun z => prodDensity b z - g z)| := by rw [← hdiff, abs_one]
        _ ≤ unifAvg (fun z => |prodDensity b z - g z|) :=
            by simpa [Real.norm_eq_abs] using norm_unifAvg_le (fun z => prodDensity b z - g z)
        _ = unifAvg (fun z => |g z - prodDensity b z|) := by
            congr 1; ext z; exact abs_sub_comm _ _
    have hfeas1 : Feasible .prob w (totalS w b + (1 - η) * x) (fun _ => 1) :=
      ⟨hasWeightedDeg_const hdeg_nonneg 1, fun _ => zero_le_one, unifAvg_const 1⟩
    have herr1 : unifAvg (fun z => |(1 : ℝ) - prodDensity b z|) ≤ 2 := by
      calc unifAvg (fun z => |(1 : ℝ) - prodDensity b z|)
          ≤ unifAvg (fun z => 1 + prodDensity b z) := unifAvg_mono fun z => by
            calc |(1 : ℝ) - prodDensity b z| ≤ |1| + |prodDensity b z| := abs_sub _ _
              _ = 1 + prodDensity b z := by rw [abs_one, abs_of_nonneg (prodDensity_nonneg hb_abs z)]
        _ = 2 := by rw [unifAvg_add, unifAvg_const, unifAvg_prodDensity]; norm_num
    calc approxError .prob w b (totalS w b + (1 - η) * x)
        ≤ unifAvg (fun z => |(1 : ℝ) - prodDensity b z|) := approxError_le_of_feasible hfeas1
      _ ≤ 2 * unifAvg (fun z => |g z - prodDensity b z|) := by linarith
      _ ≤ C * Real.exp ((-1 + V / 2 + 3 * η) * x ^ 2) := by
          dsimp only [C]; linarith

/-! ### Section 4: Blaschke factors, finite parity-times-filter test, and tilted lower bound -/

/-- Single-coordinate Blaschke factor `F_a(σ, z) = (a + σ z) / (1 + a σ z)`. -/
def blaschke (a : ℝ) (σ : Bool) (z : ℂ) : ℂ :=
  ((a : ℂ) + (sgn σ : ℂ) * z) / (1 + (a : ℂ) * (sgn σ : ℂ) * z)

lemma blaschke_den_ne_zero {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (σ : Bool) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    1 + (a : ℂ) * (sgn σ : ℂ) * z ≠ 0 := by
  intro h
  have h1 : (a : ℂ) * (sgn σ : ℂ) * z = -1 := eq_neg_of_add_eq_zero_right h
  have hnorm : ‖(a : ℂ) * (sgn σ : ℂ) * z‖ = 1 := by rw [h1, norm_neg, norm_one]
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha0,
    Real.norm_eq_abs, abs_sgn, mul_one] at hnorm
  have hle : a * ‖z‖ ≤ a * 1 := mul_le_mul_of_nonneg_left hz ha0
  linarith

lemma blaschke_norm_eq_one {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (σ : Bool) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖blaschke a σ z‖ = 1 := by
  unfold blaschke
  have hden := blaschke_den_ne_zero ha0 ha1 σ hz.le
  rw [norm_div]
  have hsq : Complex.normSq ((a : ℂ) + (sgn σ : ℂ) * z) =
      Complex.normSq (1 + (a : ℂ) * (sgn σ : ℂ) * z) := by
    have hzsq : z.re ^ 2 + z.im ^ 2 = 1 := by
      have h1 : ‖z‖ ^ 2 = 1 := by rw [hz, one_pow]
      rw [Complex.sq_norm, Complex.normSq_apply] at h1; linarith
    have hε : (sgn σ) ^ 2 = 1 := sgn_sq σ
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero]
    have hdiff : (a + sgn σ * z.re) * (a + sgn σ * z.re) + sgn σ * z.im * (sgn σ * z.im) -
        ((1 + a * sgn σ * z.re) * (1 + a * sgn σ * z.re) + a * sgn σ * z.im * (a * sgn σ * z.im)) =
        (1 - a ^ 2) * ((sgn σ) ^ 2 * (z.re ^ 2 + z.im ^ 2) - 1) := by ring
    rw [hε, hzsq] at hdiff; linarith
  have hnorm : ‖(a : ℂ) + (sgn σ : ℂ) * z‖ = ‖1 + (a : ℂ) * (sgn σ : ℂ) * z‖ := by
    rw [Complex.norm_def, Complex.norm_def, hsq]
  rw [hnorm, div_self (norm_ne_zero_iff.mpr hden)]

/-- Power series coefficients of `blaschke a σ z = ∑_k c_k (σ z)^k`. -/
def blaschkeCoeff (a : ℝ) : ℕ → ℂ
  | 0 => (a : ℂ)
  | k + 1 => ((1 - a ^ 2 : ℝ) : ℂ) * (-(a : ℂ)) ^ k

lemma blaschke_partial_sum_diff {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (σ : Bool) {z : ℂ}
    (hz : ‖z‖ ≤ 1) (M : ℕ) (hM : 1 ≤ M) :
    blaschke a σ z - ∑ k ∈ Finset.range M, blaschkeCoeff a k * ((sgn σ : ℂ) * z) ^ k =
      ((1 - a ^ 2 : ℝ) : ℂ) * ((sgn σ : ℂ) * z) * (-(a : ℂ) * ((sgn σ : ℂ) * z)) ^ (M - 1) /
        (1 + (a : ℂ) * (sgn σ : ℂ) * z) := by
  have hden := blaschke_den_ne_zero ha0 ha1 σ hz
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  rw [Finset.sum_range_succ']
  simp only [blaschkeCoeff, pow_zero, mul_one, Nat.add_sub_cancel]
  set w : ℂ := (sgn σ : ℂ) * z
  have h1 : blaschke a σ z - (a : ℂ) = ((1 - a ^ 2 : ℝ) : ℂ) * w / (1 + (a : ℂ) * w) := by
    unfold blaschke; push_cast
    have hden' : 1 + (a : ℂ) * w ≠ 0 := by simpa [w, mul_assoc] using hden
    field_simp [hden']; ring
  have hsum : ∑ k ∈ Finset.range m, ((1 - a ^ 2 : ℝ) : ℂ) * (-(a : ℂ)) ^ k * w ^ (k + 1) =
      ((1 - a ^ 2 : ℝ) : ℂ) * w * ∑ k ∈ Finset.range m, (-(a : ℂ) * w) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by rw [mul_pow, pow_succ]; ring
  have hgeom : (∑ k ∈ Finset.range m, (-(a : ℂ) * w) ^ k) * (1 + (a : ℂ) * w) =
      1 - (-(a : ℂ) * w) ^ m := by
    have h := mul_geom_sum (-(a : ℂ) * w) m
    have hneg : (-(a : ℂ) * w) - 1 = -(1 + (a : ℂ) * w) := by ring
    rw [hneg] at h
    linear_combination -h
  have hden' : 1 + (a : ℂ) * w ≠ 0 := by simpa [w, mul_assoc] using hden
  have h2 : blaschke a σ z - ((∑ k ∈ Finset.range m, ((1 - a ^ 2 : ℝ) : ℂ) * (-(a : ℂ)) ^ k * w ^ (k + 1)) + (a : ℂ)) =
      (blaschke a σ z - (a : ℂ)) - ∑ k ∈ Finset.range m, ((1 - a ^ 2 : ℝ) : ℂ) * (-(a : ℂ)) ^ k * w ^ (k + 1) := by
    ring
  rw [h2, h1, hsum]
  have h3 : ((1 - a ^ 2 : ℝ) : ℂ) * w / (1 + (a : ℂ) * w) -
      ((1 - a ^ 2 : ℝ) : ℂ) * w * ∑ k ∈ Finset.range m, (-(a : ℂ) * w) ^ k =
      ((1 - a ^ 2 : ℝ) : ℂ) * w * (1 - (∑ k ∈ Finset.range m, (-(a : ℂ) * w) ^ k) * (1 + (a : ℂ) * w)) /
        (1 + (a : ℂ) * w) := by
    rw [eq_div_iff hden', sub_mul, div_mul_cancel₀ _ hden']; ring
  rw [h3, hgeom]
  have hsub : 1 - (1 - (-(a : ℂ) * w) ^ m) = (-(a : ℂ) * w) ^ m := by ring
  rw [hsub]; simp only [w, mul_assoc]

lemma norm_blaschke_partial_sum_le {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (σ : Bool) {z : ℂ}
    (hz : ‖z‖ ≤ 1) (M : ℕ) :
    ‖∑ k ∈ Finset.range M, blaschkeCoeff a k * ((sgn σ : ℂ) * z) ^ k‖ ≤ 2 / (1 - a) := by
  have h1a : 0 < 1 - a := by linarith
  have hw : ‖(sgn σ : ℂ) * z‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sgn, one_mul]; exact hz
  cases M with
  | zero => simp; exact div_nonneg (by norm_num) h1a.le
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [blaschkeCoeff, pow_zero, mul_one]
    have ht1 : ‖(a : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg ha0]; exact ha1.le
    have ht2 : ‖∑ k ∈ Finset.range m, ((1 - a ^ 2 : ℝ) : ℂ) * (-(a : ℂ)) ^ k * ((sgn σ : ℂ) * z) ^ (k + 1)‖ ≤
        (1 - a ^ 2) * ∑ k ∈ Finset.range m, a ^ k := by
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by nlinarith),
        norm_pow, norm_neg, Complex.norm_real, Real.norm_of_nonneg ha0, norm_pow]
      exact mul_le_of_le_one_right (mul_nonneg (by nlinarith) (pow_nonneg ha0 k))
        (pow_le_one₀ (norm_nonneg _) hw)
    have hgeom : ∑ k ∈ Finset.range m, a ^ k ≤ (1 - a)⁻¹ := by
      have h := geom_sum_eq ha1.ne m
      rw [h]
      have h1 : (a ^ m - 1) / (a - 1) = (1 - a ^ m) / (1 - a) := by
        have : a - 1 = -(1 - a) := by ring
        rw [this, div_neg, ← neg_div]; congr 1; ring
      rw [h1, inv_eq_one_div]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg ha0 m]) h1a.le
    have hprod : (1 - a ^ 2) * ∑ k ∈ Finset.range m, a ^ k ≤ 1 + a := by
      calc (1 - a ^ 2) * ∑ k ∈ Finset.range m, a ^ k
          ≤ (1 - a ^ 2) * (1 - a)⁻¹ := mul_le_mul_of_nonneg_left hgeom (by nlinarith)
        _ = 1 + a := by
            have : 1 - a ^ 2 = (1 + a) * (1 - a) := by ring
            rw [this, mul_assoc, mul_inv_cancel₀ h1a.ne', mul_one]
    have hle : 1 + (1 + a) ≤ 2 / (1 - a) := by
      rw [le_div_iff₀ h1a]
      have : (2 + a) * (1 - a) = 2 - a - a ^ 2 := by ring
      nlinarith [sq_nonneg a]
    calc ‖(∑ k ∈ Finset.range m, ((1 - a ^ 2 : ℝ) : ℂ) * (-(a : ℂ)) ^ k * ((sgn σ : ℂ) * z) ^ (k + 1)) + (a : ℂ)‖
        ≤ ‖∑ k ∈ Finset.range m, ((1 - a ^ 2 : ℝ) : ℂ) * (-(a : ℂ)) ^ k * ((sgn σ : ℂ) * z) ^ (k + 1)‖ + ‖(a : ℂ)‖ :=
          norm_add_le _ _
      _ ≤ (1 + a) + 1 := add_le_add (ht2.trans hprod) ht1
      _ ≤ 2 / (1 - a) := by linarith

lemma norm_cexp_I_sub_one_le (θ : ℝ) : ‖Complex.exp (Complex.I * (θ : ℝ)) - 1‖ ≤ |θ| := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * (s : ℝ)))
      (Complex.I * Complex.exp (Complex.I * (t : ℝ))) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => Complex.I * (s : ℝ)) Complex.I t := by
      simpa using Complex.ofRealCLM.hasDerivAt.const_mul Complex.I
    convert h1.cexp using 1; ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := θ)
    (fun t _ => hderiv t) (Continuous.intervalIntegrable (by fun_prop) _ _)
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hint
  rw [← hint]
  calc ‖∫ t in (0 : ℝ)..θ, Complex.I * Complex.exp (Complex.I * (t : ℝ))‖
      ≤ (1 : ℝ) * |θ - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => by
          rw [norm_mul, Complex.norm_I, one_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    _ = |θ| := by simp

lemma norm_cexp_I_sub_lin_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℝ)) - (1 + Complex.I * (θ : ℝ))‖ ≤ θ ^ 2 / 2 := by
  have hderiv : ∀ t : ℝ, HasDerivAt
      (fun s : ℝ => Complex.exp (Complex.I * (s : ℝ)) - (1 + Complex.I * (s : ℝ)))
      (Complex.I * (Complex.exp (Complex.I * (t : ℝ)) - 1)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => Complex.I * (s : ℝ)) Complex.I t := by
      simpa using Complex.ofRealCLM.hasDerivAt.const_mul Complex.I
    have h2 := h1.cexp.sub ((hasDerivAt_const t (1 : ℂ)).add h1)
    convert h2 using 1; ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := θ)
    (fun t _ => hderiv t) (Continuous.intervalIntegrable (by fun_prop) _ _)
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, add_zero, sub_self, sub_zero] at hint
  rw [← hint]
  by_cases hθ : 0 ≤ θ
  · have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
      (f := fun t : ℝ => Complex.I * (Complex.exp (Complex.I * (t : ℝ)) - 1))
      (g := fun t : ℝ => |t|) hθ
      (ae_of_all _ fun t _ => by rw [norm_mul, Complex.norm_I, one_mul]; exact norm_cexp_I_sub_one_le t)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have hval : ∫ t in (0 : ℝ)..θ, |t| = θ ^ 2 / 2 := by
      have heq : ∫ t in (0 : ℝ)..θ, |t| = ∫ t in (0 : ℝ)..θ, t :=
        intervalIntegral.integral_congr fun t ht => by
          rw [Set.uIcc_of_le hθ] at ht; exact abs_of_nonneg ht.1
      rw [heq, integral_id]; ring
    exact hle.trans_eq hval
  · have hθ' : θ ≤ 0 := (not_le.mp hθ).le
    rw [intervalIntegral.integral_symm, norm_neg]
    have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
      (f := fun t : ℝ => Complex.I * (Complex.exp (Complex.I * (t : ℝ)) - 1))
      (g := fun t : ℝ => |t|) hθ'
      (ae_of_all _ fun t _ => by rw [norm_mul, Complex.norm_I, one_mul]; exact norm_cexp_I_sub_one_le t)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have hval : ∫ t in θ..(0 : ℝ), |t| = θ ^ 2 / 2 := by
      have heq : ∫ t in θ..(0 : ℝ), |t| = ∫ t in θ..(0 : ℝ), (-t) :=
        intervalIntegral.integral_congr fun t ht => by
          rw [Set.uIcc_of_le hθ'] at ht; exact abs_of_nonpos ht.2
      rw [heq, intervalIntegral.integral_neg, integral_id]; ring
    exact hle.trans_eq hval

/-- Local parity expectation of the Blaschke factor and its phase estimate `|φ_s(v) - e^{i s v}| ≤ b² v² / 2`. -/
lemma blaschke_parity_expect_bound {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) (v : ℝ) :
    let s := Real.sqrt (1 - b ^ 2)
    let a := b / (1 + s)
    let φ := ((1 + b : ℂ) * blaschke a true (Complex.exp (Complex.I * (v : ℝ))) -
              (1 - b : ℂ) * blaschke a false (Complex.exp (Complex.I * (v : ℝ)))) / 2
    ‖φ - Complex.exp (Complex.I * (s * v : ℝ))‖ ≤ b ^ 2 * v ^ 2 / 2 := by
  intro s a φ
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have hs_sq : s ^ 2 = 1 - b ^ 2 := Real.sq_sqrt (by nlinarith)
  have ha0 : 0 ≤ a := by dsimp only [a]; positivity
  have ha1 : a < 1 := by
    dsimp only [a]; rw [div_lt_one (by linarith)]; linarith
  have h1a2 : 1 + a ^ 2 = 2 / (1 + s) := by
    dsimp only [a]
    have h1s : 1 + s ≠ 0 := by linarith
    field_simp [h1s]; nlinarith [hs_sq]
  have h1ma2 : 1 - a ^ 2 = 2 * s / (1 + s) := by
    dsimp only [a]
    have h1s : 1 + s ≠ 0 := by linarith
    field_simp [h1s]; nlinarith [hs_sq]
  -- Closed form of φ = (s - i b² sin v) / (s cos v - i sin v)
  have hden_norm : s ≤ ‖(s * Real.cos v : ℝ) - Complex.I * (Real.sin v : ℝ)‖ := by
    have hsq : s ^ 2 ≤ ((s * Real.cos v) ^ 2 + (Real.sin v) ^ 2) := by
      have hcs : (Real.cos v) ^ 2 + (Real.sin v) ^ 2 = 1 := Real.cos_sq_add_sin_sq v
      have hs1 : s ^ 2 ≤ 1 := by linarith [sq_nonneg b]
      nlinarith [sq_nonneg (Real.sin v)]
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, sub_zero, Complex.sub_im,
      Complex.mul_im, one_mul, zero_sub, neg_mul]
    exact Real.le_sqrt_of_sq_le (by linarith [sq (s * Real.cos v), sq (Real.sin v)])
  have hden_ne : ((s * Real.cos v : ℝ) : ℂ) - Complex.I * (Real.sin v : ℝ) ≠ 0 := by
    intro h; rw [h, norm_zero] at hden_norm; linarith
  have hφ_eq : φ = ((s : ℂ) - Complex.I * ((b ^ 2 * Real.sin v : ℝ) : ℂ)) /
      (((s * Real.cos v : ℝ) : ℂ) - Complex.I * (Real.sin v : ℝ)) := by
    set e : ℂ := Complex.exp (Complex.I * (v : ℝ))
    have he_norm : ‖e‖ = 1 := by
      dsimp only [e]; rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I v
    have hd1 : 1 + (a : ℂ) * e ≠ 0 := by
      simpa [sgn] using blaschke_den_ne_zero ha0 ha1 true he_norm.le
    have hd2 : 1 - (a : ℂ) * e ≠ 0 := by
      simpa [sgn, mul_neg_one, ← sub_eq_add_neg] using blaschke_den_ne_zero ha0 ha1 false he_norm.le
    have he_inv : e ≠ 0 := Complex.exp_ne_zero _
    have he_exp : e = (Real.cos v : ℂ) + (Real.sin v : ℂ) * Complex.I := by
      dsimp only [e]; rw [mul_comm Complex.I, Complex.exp_mul_I]
      simp [Complex.ofReal_cos, Complex.ofReal_sin]
    have he_inv_exp : e⁻¹ = (Real.cos v : ℂ) - (Real.sin v : ℂ) * Complex.I := by
      have h3 : e⁻¹ = Complex.exp (-(Complex.I * (v : ℝ))) := (Complex.exp_neg _).symm
      rw [h3]
      have : -(Complex.I * (v : ℝ)) = ((-v : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.exp_mul_I]
      simp [Complex.ofReal_cos, Complex.ofReal_sin]; ring
    have hcos : (Real.cos v : ℂ) = (e + e⁻¹) / 2 := by rw [he_inv_exp, he_exp]; ring
    have hsin : Complex.I * (Real.sin v : ℂ) = (e - e⁻¹) / 2 := by rw [he_inv_exp, he_exp]; ring
    have hφ_def : φ = ((1 + (b : ℂ)) * (((a : ℂ) + e) / (1 + (a : ℂ) * e)) -
        (1 - (b : ℂ)) * (((a : ℂ) - e) / (1 - (a : ℂ) * e))) / 2 := by
      dsimp only [φ, blaschke, sgn]; simp only [↓reduceIte, Bool.false_eq_true, Complex.ofReal_one,
        Complex.ofReal_neg, one_mul, mul_one, neg_mul, mul_neg, ← sub_eq_add_neg]; rfl
    rw [hφ_def]
    have haC : (a : ℂ) * (1 + (s : ℂ)) = (b : ℂ) := by
      have : a * (1 + s) = b := by dsimp only [a]; field_simp [(by linarith : 1 + s ≠ 0)]
      exact_mod_cast this
    have h1sC : (1 : ℂ) + (s : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (1 : ℝ) + s ≠ 0)
    have h1a2C : (1 : ℂ) + (a : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (by positivity : (1 : ℝ) + a ^ 2 ≠ 0)
    have hs_eq_a : (s : ℂ) = (1 - (a : ℂ) ^ 2) / (1 + (a : ℂ) ^ 2) := by
      have : s = (1 - a ^ 2) / (1 + a ^ 2) := by
        rw [h1a2, h1ma2]; field_simp [(by linarith : 1 + s ≠ 0)]
      exact_mod_cast this
    have hb_eq_a : (b : ℂ) = 2 * (a : ℂ) / (1 + (a : ℂ) ^ 2) := by
      have : b = 2 * a / (1 + a ^ 2) := by
        rw [h1a2]; dsimp only [a]; field_simp [(by linarith : 1 + s ≠ 0)]
      exact_mod_cast this
    have hden_e : (((s * Real.cos v : ℝ) : ℂ) - Complex.I * (Real.sin v : ℝ)) =
        ((1 + (s : ℂ)) / (2 * e)) * (e ^ 2 * (a : ℂ) ^ 2 - 1) * (-1) := by
      simp only [Complex.ofReal_mul]
      rw [hcos, hsin, hs_eq_a]; field_simp [he_inv, h1a2C]; ring
    have hnum_e : ((s : ℂ) - Complex.I * ((b ^ 2 * Real.sin v : ℝ) : ℂ)) =
        (s : ℂ) - (b : ℂ) ^ 2 * ((e - e⁻¹) / 2) := by
      simp only [Complex.ofReal_mul, Complex.ofReal_pow]
      rw [← hsin]; ring
    rw [eq_div_iff hden_ne, hnum_e, hden_e, hs_eq_a, hb_eq_a]
    field_simp [hd1, hd2, he_inv, h1a2C]; ring
  rw [hφ_eq]
  -- Bound ‖N(v) - e^{i s v} D(v)‖ ≤ s b² v² / 2 by FTC
  let f : ℝ → ℂ := fun u =>
    ((s : ℂ) - Complex.I * ((b ^ 2 * Real.sin u : ℝ) : ℂ)) -
    Complex.exp (Complex.I * (s * u : ℝ)) * (((s * Real.cos u : ℝ) : ℂ) - Complex.I * (Real.sin u : ℝ))
  have hf_deriv : ∀ u : ℝ,
      HasDerivAt f (Complex.I * ((b ^ 2 * Real.cos u : ℝ) : ℂ) * (Complex.exp (Complex.I * (s * u : ℝ)) - 1)) u := by
    intro u
    have hsin_d : HasDerivAt (fun t : ℝ => (Real.sin t : ℂ)) (Real.cos u : ℂ) u :=
      (Real.hasDerivAt_sin u).ofReal_comp
    have hcos_d : HasDerivAt (fun t : ℝ => (Real.cos t : ℂ)) (-(Real.sin u : ℂ)) u := by
      simpa using (Real.hasDerivAt_cos u).ofReal_comp
    have h1 : HasDerivAt (fun t : ℝ => (s : ℂ) - Complex.I * ((b ^ 2 * Real.sin t : ℝ) : ℂ))
        (-(Complex.I * ((b ^ 2 : ℝ) : ℂ) * (Real.cos u : ℂ))) u := by
      have heq : (fun t : ℝ => (s : ℂ) - Complex.I * ((b ^ 2 * Real.sin t : ℝ) : ℂ)) =
          fun t => (s : ℂ) - (Complex.I * ((b ^ 2 : ℝ) : ℂ)) * (Real.sin t : ℂ) := by
        ext t; push_cast; ring
      rw [heq]
      have := (hasDerivAt_const u (s : ℂ)).sub (hsin_d.const_mul (Complex.I * ((b ^ 2 : ℝ) : ℂ)))
      convert this using 1; ring
    have hexp_d : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (s * t : ℝ)))
        (Complex.I * (s : ℂ) * Complex.exp (Complex.I * (s * u : ℝ))) u := by
      have heq : (fun t : ℝ => Complex.I * ((s * t : ℝ) : ℂ)) =
          fun t : ℝ => (Complex.I * (s : ℂ)) * (t : ℂ) := by ext t; push_cast; ring
      have ha : HasDerivAt (fun t : ℝ => Complex.I * ((s * t : ℝ) : ℂ)) (Complex.I * (s : ℂ)) u := by
        rw [heq]; simpa using Complex.ofRealCLM.hasDerivAt.const_mul (Complex.I * (s : ℂ))
      convert ha.cexp using 1; ring
    have hD_d : HasDerivAt (fun t : ℝ => ((s * Real.cos t : ℝ) : ℂ) - Complex.I * (Real.sin t : ℂ))
        ((s : ℂ) * (-(Real.sin u : ℂ)) - Complex.I * (Real.cos u : ℂ)) u := by
      have heq : (fun t : ℝ => ((s * Real.cos t : ℝ) : ℂ) - Complex.I * (Real.sin t : ℂ)) =
          fun t => (s : ℂ) * (Real.cos t : ℂ) - Complex.I * (Real.sin t : ℂ) := by
        ext t; push_cast; rfl
      rw [heq]
      exact (hcos_d.const_mul (s : ℂ)).sub (hsin_d.const_mul Complex.I)
    have htot := h1.sub (hexp_d.mul hD_d)
    convert htot using 1
    have hs2C : (s : ℂ) ^ 2 = 1 - (b : ℂ) ^ 2 := by exact_mod_cast hs_sq
    simp only [Complex.ofReal_mul, Complex.ofReal_pow]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination Complex.I * (Real.cos u : ℂ) * Complex.exp (Complex.I * ((s : ℂ) * (u : ℂ))) * hs2C -
      (s : ℂ) * (Real.sin u : ℂ) * Complex.exp (Complex.I * ((s : ℂ) * (u : ℂ))) *
        (by linear_combination hI2 : Complex.I ^ 2 + 1 = 0)
  have hf0 : f 0 = 0 := by dsimp only [f]; simp
  have hf_int := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := v)
    (fun u _ => hf_deriv u) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [hf0, sub_zero] at hf_int
  have hderiv_bound : ∀ u : ℝ,
      ‖Complex.I * ((b ^ 2 * Real.cos u : ℝ) : ℂ) * (Complex.exp (Complex.I * (s * u : ℝ)) - 1)‖ ≤
        (s * b ^ 2) * |u| := by
    intro u
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg (sq_nonneg b)]
    have hcos1 : |Real.cos u| ≤ 1 := Real.abs_cos_le_one u
    have hexp := norm_cexp_I_sub_one_le (s * u)
    rw [abs_mul, abs_of_pos hs_pos] at hexp
    calc b ^ 2 * |Real.cos u| * ‖Complex.exp (Complex.I * (s * u : ℝ)) - 1‖
        ≤ (b ^ 2 * 1) * (s * |u|) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hcos1 (sq_nonneg b)) hexp (norm_nonneg _) (by positivity)
      _ = s * b ^ 2 * |u| := by ring
  have hf_bound : ‖f v‖ ≤ s * b ^ 2 * v ^ 2 / 2 := by
    rw [← hf_int]
    by_cases hv : 0 ≤ v
    · have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hv
        (ae_of_all _ fun u _ => hderiv_bound u)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      have hval : ∫ u in (0 : ℝ)..v, (s * b ^ 2) * |u| = s * b ^ 2 * v ^ 2 / 2 := by
        rw [intervalIntegral.integral_const_mul]
        have heq : ∫ u in (0 : ℝ)..v, |u| = ∫ u in (0 : ℝ)..v, u :=
          intervalIntegral.integral_congr fun u hu => by
            rw [Set.uIcc_of_le hv] at hu; exact abs_of_nonneg hu.1
        rw [heq, integral_id]; ring
      exact hle.trans_eq hval
    · have hv' : v ≤ 0 := (not_le.mp hv).le
      rw [intervalIntegral.integral_symm, norm_neg]
      have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hv'
        (ae_of_all _ fun u _ => hderiv_bound u)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      have hval : ∫ u in v..(0 : ℝ), (s * b ^ 2) * |u| = s * b ^ 2 * v ^ 2 / 2 := by
        rw [intervalIntegral.integral_const_mul]
        have heq : ∫ u in v..(0 : ℝ), |u| = ∫ u in v..(0 : ℝ), (-u) :=
          intervalIntegral.integral_congr fun u hu => by
            rw [Set.uIcc_of_le hv'] at hu; exact abs_of_nonpos hu.2
        rw [heq, intervalIntegral.integral_neg, integral_id]; ring
      exact hle.trans_eq hval
  have hsub : ((s : ℂ) - Complex.I * ((b ^ 2 * Real.sin v : ℝ) : ℂ)) /
        (((s * Real.cos v : ℝ) : ℂ) - Complex.I * (Real.sin v : ℝ)) -
      Complex.exp (Complex.I * (s * v : ℝ)) =
      f v / (((s * Real.cos v : ℝ) : ℂ) - Complex.I * (Real.sin v : ℝ)) := by
    dsimp only [f]; field_simp [hden_ne]
  rw [hsub, norm_div]
  calc ‖f v‖ / ‖((s * Real.cos v : ℝ) : ℂ) - Complex.I * (Real.sin v : ℝ)‖
      ≤ (s * b ^ 2 * v ^ 2 / 2) / s :=
        div_le_div₀ (by positivity) hf_bound hs_pos hden_norm
    _ = b ^ 2 * v ^ 2 / 2 := by field_simp [hs_pos.ne']

/-- Tilted Blaschke identity (lines 1715-1718 of `main.tex`). -/
lemma blaschke_tilted_identity {a r : ℝ} (ha0 : 0 ≤ a) (hr0 : 0 < r) (hr1 : r ≤ 1) (har : a < r)
    (σ : Bool) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    blaschke (a / r) σ ((r : ℂ) * z) =
      (((a * (1 - r ^ 2) : ℝ) : ℂ) + ((r ^ 2 - a ^ 2 : ℝ) : ℂ) * blaschke a σ z) /
        ((r * (1 - a ^ 2) : ℝ) : ℂ) := by
  have ha1 : a < 1 := lt_of_lt_of_le har hr1
  have hden1 := blaschke_den_ne_zero ha0 ha1 σ hz
  have hden2 : 1 + ((a / r : ℝ) : ℂ) * (sgn σ : ℂ) * ((r : ℂ) * z) =
      1 + (a : ℂ) * (sgn σ : ℂ) * z := by
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hr0.ne']
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have h1a2C : (1 - (a : ℂ) ^ 2) ≠ 0 := by
    have hpos : 0 < 1 - a ^ 2 := by nlinarith
    exact_mod_cast hpos.ne'
  unfold blaschke
  rw [hden2]
  push_cast
  field_simp [hden1, hrC, h1a2C]
  ring

set_option maxHeartbeats 400000 in
/-- Tilted local parity expectation bound: `|(1 - k) + k φ_s(v) - e^{i q v}| ≤ (k - q²) v² / 2`. -/
lemma blaschke_tilted_parity_bound {b v_tilt : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1)
    (hv : 0 ≤ v_tilt)
    (hact : b / (1 + Real.sqrt (1 - b ^ 2)) < Real.exp (-v_tilt)) (v : ℝ) :
    let s := Real.sqrt (1 - b ^ 2)
    let a := b / (1 + s)
    let r := Real.exp (-v_tilt)
    let G := Real.cosh v_tilt - s * Real.sinh v_tilt
    let q := (s * Real.cosh v_tilt - Real.sinh v_tilt) / G
    let k := q / s
    let ψ := ((1 + b : ℂ) * blaschke (a / r) true ((r : ℂ) * Complex.exp (Complex.I * (v : ℝ))) -
              (1 - b : ℂ) * blaschke (a / r) false ((r : ℂ) * Complex.exp (Complex.I * (v : ℝ)))) / 2
    0 < G ∧ 0 < q ∧ q ≤ s ∧
    ‖ψ - (G : ℂ) * Complex.exp (Complex.I * (q * v : ℝ))‖ ≤ G * ((k - q ^ 2) * v ^ 2 / 2) := by
  intro s a r G q k ψ
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have hs_le : s ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
  have hs_sq : s ^ 2 = 1 - b ^ 2 := Real.sq_sqrt (by nlinarith)
  have ha0 : 0 ≤ a := by dsimp only [a]; positivity
  have ha1 : a < 1 := by dsimp only [a]; rw [div_lt_one (by linarith)]; linarith
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_le : r ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have har : a < r := hact
  have ha2 : a ^ 2 = (1 - s) / (1 + s) := by
    dsimp only [a]; field_simp [(by linarith : 1 + s ≠ 0)]; nlinarith [hs_sq]
  have h1a2 : 1 + a ^ 2 = 2 / (1 + s) := by
    rw [ha2]; field_simp [(by linarith : 1 + s ≠ 0)]; ring
  have h1ma2 : 1 - a ^ 2 = 2 * s / (1 + s) := by
    rw [ha2]; field_simp [(by linarith : 1 + s ≠ 0)]; ring
  have hG_eq : G = (r ^ 2 + a ^ 2) / (r * (1 + a ^ 2)) := by
    dsimp only [G, r]
    rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg, h1a2]
    have h1s : 1 + s ≠ 0 := by linarith
    have hexp : Real.exp v_tilt ≠ 0 := (Real.exp_pos _).ne'
    have h2 : (1 + s) ≠ 0 := h1s
    rw [ha2]; field_simp [h1s, hexp]; ring
  have hG_pos : 0 < G := by rw [hG_eq]; positivity
  have hq_eq : q = (r ^ 2 - a ^ 2) / (r ^ 2 + a ^ 2) := by
    have hnum : s * Real.cosh v_tilt - Real.sinh v_tilt = (r ^ 2 - a ^ 2) / (r * (1 + a ^ 2)) := by
      dsimp only [r]
      rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg, h1a2, ha2]
      have h1s : 1 + s ≠ 0 := by linarith
      have hexp : Real.exp v_tilt ≠ 0 := (Real.exp_pos _).ne'
      field_simp [h1s, hexp]; ring
    dsimp only [q]; rw [hnum, hG_eq]
    field_simp [hr_pos.ne', (by positivity : 1 + a ^ 2 ≠ 0), (by positivity : r ^ 2 + a ^ 2 ≠ 0)]
  have hq_pos : 0 < q := by
    rw [hq_eq]
    have : a ^ 2 < r ^ 2 := by nlinarith
    exact div_pos (by linarith) (by positivity)
  have hq_le_s : q ≤ s := by
    rw [hq_eq, div_le_iff₀ (by positivity)]
    have h1 : s = (1 - a ^ 2) / (1 + a ^ 2) := by
      rw [h1a2, h1ma2]; field_simp [(by linarith : 1 + s ≠ 0)]
    rw [h1]
    have h1a2p : 0 < 1 + a ^ 2 := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ h1a2p]
    have : (1 - a ^ 2) * (r ^ 2 + a ^ 2) - (r ^ 2 - a ^ 2) * (1 + a ^ 2) = 2 * a ^ 2 * (1 - r ^ 2) := by
      ring
    have hr1 : 0 ≤ 1 - r ^ 2 := by nlinarith
    have hnn : 0 ≤ 2 * a ^ 2 * (1 - r ^ 2) := by positivity
    linarith
  refine ⟨hG_pos, hq_pos, hq_le_s, ?_⟩
  have hk_nonneg : 0 ≤ k := div_nonneg hq_pos.le hs_pos.le
  have hk_le_one : k ≤ 1 := (div_le_one hs_pos).mpr hq_le_s
  -- Express ψ = G * ((1 - k) + k * φ)
  let φ : ℂ := ((1 + b : ℂ) * blaschke a true (Complex.exp (Complex.I * (v : ℝ))) -
                (1 - b : ℂ) * blaschke a false (Complex.exp (Complex.I * (v : ℝ)))) / 2
  have he_norm : ‖Complex.exp (Complex.I * (v : ℝ))‖ ≤ 1 := by
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hψ_eq : ψ = (G : ℂ) * (((1 - k : ℝ) : ℂ) + (k : ℂ) * φ) := by
    dsimp only [ψ, φ]
    rw [blaschke_tilted_identity ha0 hr_pos hr_le har true he_norm,
      blaschke_tilted_identity ha0 hr_pos hr_le har false he_norm]
    have hGk : G * k = (r ^ 2 - a ^ 2) / (r * (1 - a ^ 2)) := by
      dsimp only [k]; rw [hG_eq, hq_eq]
      have hs_eq' : s = (1 - a ^ 2) / (1 + a ^ 2) := by
        rw [h1a2, h1ma2]; field_simp [(by linarith : 1 + s ≠ 0)]
      rw [hs_eq']
      have h1a2p : 1 + a ^ 2 ≠ 0 := by positivity
      have h1ma2p : 1 - a ^ 2 ≠ 0 := by nlinarith
      have hr2a2 : r ^ 2 + a ^ 2 ≠ 0 := by positivity
      field_simp [hr_pos.ne', h1a2p, h1ma2p, hr2a2]
    have hG1k : G * (1 - k) = a * (1 - r ^ 2) * b / (r * (1 - a ^ 2)) := by
      have hb_eq : b = 2 * a / (1 + a ^ 2) := by
        rw [h1a2]; dsimp only [a]; field_simp [(by linarith : 1 + s ≠ 0)]
      rw [mul_sub, mul_one, hGk, hG_eq, hb_eq]
      have h1a2p : 1 + a ^ 2 ≠ 0 := by positivity
      have h1ma2p : 1 - a ^ 2 ≠ 0 := by nlinarith
      field_simp [hr_pos.ne', h1a2p, h1ma2p]; ring
    have hGkC : (G : ℂ) * (k : ℂ) = ((r ^ 2 - a ^ 2 : ℝ) : ℂ) / ((r * (1 - a ^ 2) : ℝ) : ℂ) := by
      exact_mod_cast hGk
    have hG1kC : (G : ℂ) * ((1 - k : ℝ) : ℂ) =
        ((a * (1 - r ^ 2) : ℝ) : ℂ) * (b : ℂ) / ((r * (1 - a ^ 2) : ℝ) : ℂ) := by
      have : G * (1 - k) = a * (1 - r ^ 2) * b / (r * (1 - a ^ 2)) := hG1k
      exact_mod_cast this
    have hdenC : ((r * (1 - a ^ 2) : ℝ) : ℂ) ≠ 0 := by
      have hpos : 0 < r * (1 - a ^ 2) := mul_pos hr_pos (by nlinarith)
      exact Complex.ofReal_ne_zero.mpr hpos.ne'
    calc ((1 + (b : ℂ)) * ((((a * (1 - r ^ 2) : ℝ) : ℂ) +
              ((r ^ 2 - a ^ 2 : ℝ) : ℂ) * blaschke a true (Complex.exp (Complex.I * (v : ℝ)))) /
              ((r * (1 - a ^ 2) : ℝ) : ℂ)) -
          (1 - (b : ℂ)) * ((((a * (1 - r ^ 2) : ℝ) : ℂ) +
              ((r ^ 2 - a ^ 2 : ℝ) : ℂ) * blaschke a false (Complex.exp (Complex.I * (v : ℝ)))) /
              ((r * (1 - a ^ 2) : ℝ) : ℂ))) / 2
        = ((a * (1 - r ^ 2) : ℝ) : ℂ) * (b : ℂ) / ((r * (1 - a ^ 2) : ℝ) : ℂ) +
          ((r ^ 2 - a ^ 2 : ℝ) : ℂ) / ((r * (1 - a ^ 2) : ℝ) : ℂ) *
            (((1 + (b : ℂ)) * blaschke a true (Complex.exp (Complex.I * (v : ℝ))) -
              (1 - (b : ℂ)) * blaschke a false (Complex.exp (Complex.I * (v : ℝ)))) / 2) := by
          field_simp [hdenC]; ring
      _ = (G : ℂ) * (((1 - k : ℝ) : ℂ) + (k : ℂ) *
            (((1 + (b : ℂ)) * blaschke a true (Complex.exp (Complex.I * (v : ℝ))) -
              (1 - (b : ℂ)) * blaschke a false (Complex.exp (Complex.I * (v : ℝ)))) / 2)) := by
          rw [← hG1kC, ← hGkC]; ring
  rw [hψ_eq, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hG_pos.le]
  refine mul_le_mul_of_nonneg_left ?_ hG_pos.le
  -- Split into |(1-k) + k e^{i s v} - e^{i q v}| + k |φ - e^{i s v}|
  have h1 : ‖((1 - k : ℝ) : ℂ) + (k : ℂ) * Complex.exp (Complex.I * (s * v : ℝ)) -
      Complex.exp (Complex.I * (q * v : ℝ))‖ ≤ (k * s ^ 2 - q ^ 2) * v ^ 2 / 2 := by
    have hmul : ‖((1 - k : ℝ) : ℂ) + (k : ℂ) * Complex.exp (Complex.I * (s * v : ℝ)) -
        Complex.exp (Complex.I * (q * v : ℝ))‖ =
        ‖(((1 - k : ℝ) : ℂ) + (k : ℂ) * Complex.exp (Complex.I * (s * v : ℝ)) -
          Complex.exp (Complex.I * (q * v : ℝ))) * Complex.exp (Complex.I * (-(q * v) : ℝ))‖ := by
      have hn : ‖Complex.exp (Complex.I * (-(q * v) : ℝ))‖ = 1 := by
        rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I _
      rw [norm_mul, hn, mul_one]
    rw [hmul]
    have hks : k * s = q := div_mul_cancel₀ q hs_pos.ne'
    have hexp_ident : (((1 - k : ℝ) : ℂ) + (k : ℂ) * Complex.exp (Complex.I * (s * v : ℝ)) -
        Complex.exp (Complex.I * (q * v : ℝ))) * Complex.exp (Complex.I * (-(q * v) : ℝ)) =
        ((1 - k : ℝ) : ℂ) * (Complex.exp (Complex.I * (-(q * v) : ℝ)) - (1 + Complex.I * (-(q * v) : ℝ))) +
        (k : ℂ) * (Complex.exp (Complex.I * ((s - q) * v : ℝ)) - (1 + Complex.I * ((s - q) * v : ℝ))) := by
      have he1 : Complex.exp (Complex.I * (s * v : ℝ)) * Complex.exp (Complex.I * (-(q * v) : ℝ)) =
          Complex.exp (Complex.I * ((s - q) * v : ℝ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have he2 : Complex.exp (Complex.I * (q * v : ℝ)) * Complex.exp (Complex.I * (-(q * v) : ℝ)) = 1 := by
        rw [← Complex.exp_add]; convert Complex.exp_zero; push_cast; ring
      have hlin0 : (1 - k) * (-(q * v)) + k * ((s - q) * v) = 0 := by
        have : (1 - k) * (-(q * v)) + k * ((s - q) * v) = (k * s - q) * v := by ring
        rw [this, hks, sub_self, zero_mul]
      have hlinC : ((1 - k : ℝ) : ℂ) * (-(q * v : ℝ) : ℂ) + (k : ℂ) * (((s - q) * v : ℝ) : ℂ) = 0 := by
        exact_mod_cast hlin0
      calc (((1 - k : ℝ) : ℂ) + (k : ℂ) * Complex.exp (Complex.I * (s * v : ℝ)) -
              Complex.exp (Complex.I * (q * v : ℝ))) * Complex.exp (Complex.I * (-(q * v) : ℝ))
          = ((1 - k : ℝ) : ℂ) * Complex.exp (Complex.I * (-(q * v) : ℝ)) +
            (k : ℂ) * (Complex.exp (Complex.I * (s * v : ℝ)) * Complex.exp (Complex.I * (-(q * v) : ℝ))) -
            Complex.exp (Complex.I * (q * v : ℝ)) * Complex.exp (Complex.I * (-(q * v) : ℝ)) := by ring
        _ = ((1 - k : ℝ) : ℂ) * Complex.exp (Complex.I * (-(q * v) : ℝ)) +
            (k : ℂ) * Complex.exp (Complex.I * ((s - q) * v : ℝ)) - 1 := by rw [he1, he2]
        _ = ((1 - k : ℝ) : ℂ) * (Complex.exp (Complex.I * (-(q * v) : ℝ)) - (1 + Complex.I * (-(q * v) : ℝ))) +
            (k : ℂ) * (Complex.exp (Complex.I * ((s - q) * v : ℝ)) - (1 + Complex.I * ((s - q) * v : ℝ))) := by
            push_cast at hlinC ⊢
            linear_combination Complex.I * hlinC
    rw [hexp_ident]
    calc _ ≤ ‖((1 - k : ℝ) : ℂ) * (Complex.exp (Complex.I * (-(q * v) : ℝ)) - (1 + Complex.I * (-(q * v) : ℝ)))‖ +
             ‖(k : ℂ) * (Complex.exp (Complex.I * ((s - q) * v : ℝ)) - (1 + Complex.I * ((s - q) * v : ℝ)))‖ :=
          norm_add_le _ _
      _ ≤ (1 - k) * ((-(q * v)) ^ 2 / 2) + k * (((s - q) * v) ^ 2 / 2) := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hk_nonneg]
          exact add_le_add
            (mul_le_mul_of_nonneg_left (norm_cexp_I_sub_lin_le _) (by linarith))
            (mul_le_mul_of_nonneg_left (norm_cexp_I_sub_lin_le _) hk_nonneg)
      _ = (k * s ^ 2 - q ^ 2) * v ^ 2 / 2 := by
          have : (1 - k) * ((-(q * v)) ^ 2 / 2) + k * (((s - q) * v) ^ 2 / 2) =
              (k * s ^ 2 + q ^ 2 - 2 * (k * s) * q) * v ^ 2 / 2 := by ring
          rw [this, hks]; ring
  have h2 : ‖(k : ℂ) * (φ - Complex.exp (Complex.I * (s * v : ℝ)))‖ ≤ k * (b ^ 2 * v ^ 2 / 2) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk_nonneg]
    exact mul_le_mul_of_nonneg_left (blaschke_parity_expect_bound hb0 hb1 v) hk_nonneg
  have hsplit : (((1 - k : ℝ) : ℂ) + (k : ℂ) * φ) - Complex.exp (Complex.I * (q * v : ℝ)) =
      (((1 - k : ℝ) : ℂ) + (k : ℂ) * Complex.exp (Complex.I * (s * v : ℝ)) -
        Complex.exp (Complex.I * (q * v : ℝ))) +
      (k : ℂ) * (φ - Complex.exp (Complex.I * (s * v : ℝ))) := by ring
  rw [hsplit]
  calc _ ≤ (k * s ^ 2 - q ^ 2) * v ^ 2 / 2 + k * (b ^ 2 * v ^ 2 / 2) :=
        (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = (k - q ^ 2) * v ^ 2 / 2 := by
        have : k * s ^ 2 + k * b ^ 2 = k := by nlinarith [hs_sq]
        nlinarith [sq_nonneg v]

/-- Telescoping bound on complex products: if `‖a_i‖ ≤ 1` and `‖b_i‖ ≤ 1`, then
`‖∏ a_i - ∏ b_i‖ ≤ ∑ ‖a_i - b_i‖`. -/
lemma norm_prod_sub_prod_le {α : Type*} (s : Finset α) (f g : α → ℂ)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) (hg : ∀ i ∈ s, ‖g i‖ ≤ 1) :
    ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ ≤ ∑ i ∈ s, ‖f i - g i‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have hsplit : f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i =
        (f a - g a) * ∏ i ∈ s, f i + g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i) := by ring
    rw [hsplit]
    have hpf : ‖∏ i ∈ s, f i‖ ≤ 1 := by
      rw [norm_prod]
      have := prod_le_prod_nonneg s (fun _ _ => norm_nonneg _)
        (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (g := fun _ => 1)
      simpa using this
    have hga : ‖g a‖ ≤ 1 := hg a (Finset.mem_insert_self a s)
    calc ‖(f a - g a) * ∏ i ∈ s, f i + g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i)‖
        ≤ ‖(f a - g a) * ∏ i ∈ s, f i‖ + ‖g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i)‖ := norm_add_le _ _
      _ ≤ ‖f a - g a‖ * 1 + 1 * ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ := by
          rw [norm_mul, norm_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left hpf (norm_nonneg _))
            (mul_le_mul_of_nonneg_right hga (norm_nonneg _))
      _ ≤ ‖f a - g a‖ + ∑ i ∈ s, ‖f i - g i‖ := by
          rw [mul_one, one_mul]
          exact add_le_add_right
            (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
                (fun i hi => hg i (Finset.mem_insert_of_mem hi))) _

private lemma tendsto_finset_prod' {α β : Type*} {l : Filter β} {R : Type*}
    [CommMonoid R] [TopologicalSpace R] [ContinuousMul R]
    (s : Finset α) (f : α → β → R) (g : α → R)
    (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (g i))) :
    Tendsto (fun b => ∏ i ∈ s, f i b) l (nhds (∏ i ∈ s, g i)) := by
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_prod' {α X R : Type*} [TopologicalSpace X]
    [CommMonoid R] [TopologicalSpace R] [ContinuousMul R]
    (s : Finset α) (f : α → X → R) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∏ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Filtered Blaschke test with optional exponential tilt `t ≥ 0` (covers both the finite
parity-times-filter test at `t = 0` and the tilted lower bound `eq:lawtilt` at `t > 0`). -/
private lemma blaschke_filtered_test {I : Type} [Fintype I] {w b : I → ℝ}
    (hw : ∀ i, 0 < w i) (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, b i < 1)
    {t A C_kern : ℝ} (ht : 0 ≤ t) (_hA : 0 < A)
    {p : ℝ → ℝ} (hp0 : ∀ u, 0 ≤ p u) (hp_int : Integrable p) (hp_one : ∫ u, p u = 1)
    (hp_sq : Integrable (fun u => u ^ 2 * p u)) (hp_mom : ∫ u, u ^ 2 * p u ≤ C_kern / A ^ 2)
    (hp_band : ∀ ω : ℝ, A < |ω| → ∫ u : ℝ, (p u : ℂ) * Complex.exp (Complex.I * (ω * u : ℝ)) = 0)
    (hact : ∀ i, b i / (1 + coordS b i) < Real.exp (-(t * w i))) :
    let G_i : I → ℝ := fun i => Real.cosh (t * w i) - coordS b i * Real.sinh (t * w i)
    let q_i : I → ℝ := fun i => (coordS b i * Real.cosh (t * w i) - Real.sinh (t * w i)) / G_i i
    let k_i : I → ℝ := fun i => q_i i / coordS b i
    let G : ℝ := ∏ i : I, G_i i
    let R_t : ℝ := ∑ i : I, w i * q_i i
    let V_t : ℝ := ∑ i : I, (w i) ^ 2 * (k_i i - (q_i i) ^ 2)
    ∃ g : Cube I → ℝ,
      (∀ x, |g x| ≤ 1) ∧
      HasWeightedDeg w (R_t + A) g ∧
      Real.exp (t * (R_t - A)) * G * (1 - C_kern * V_t / (2 * A ^ 2)) ≤
        unifAvg (fun x => prodDensity b x * walsh Finset.univ x * g x) := by
  intro G_i q_i k_i G R_t V_t
  let a : I → ℝ := fun i => b i / (1 + coordS b i)
  let r : I → ℝ := fun i => Real.exp (-(t * w i))
  let α : I → ℝ := fun i => a i / r i
  have hα0 : ∀ i, 0 ≤ α i := fun i => by
    dsimp only [α, a, r, coordS]
    exact div_nonneg (div_nonneg (hb0 i) (by linarith [Real.sqrt_nonneg (1 - (b i) ^ 2)])) (Real.exp_pos _).le
  have hα1 : ∀ i, α i < 1 := fun i => by
    dsimp only [α, a, r]; rw [div_lt_one (Real.exp_pos _)]; exact hact i
  have hr_pos : ∀ i, 0 < r i := fun i => Real.exp_pos _
  have hr_le : ∀ i, r i ≤ 1 := fun i => Real.exp_le_one_iff.mpr (by nlinarith [hw i])
  -- Define the complex filtered function Φ_x(r) = ∫ p(u) e^{-i u R_t} ∏_i F_{α_i}(x_i, r_i e^{i u w_i}) du
  let Φ : Cube I → ℂ := fun x =>
    ∫ u : ℝ, (p u : ℂ) * Complex.exp (Complex.I * (-(R_t * u) : ℝ)) *
      ∏ i : I, blaschke (α i) (x i) ((r i : ℂ) * Complex.exp (Complex.I * (w i * u : ℝ)))
  -- First show Φ x equals a finite sum over k : I → ℕ with |∑ k i w i - R_t| ≤ A
  -- Choose M large enough that M * w_min > R_t + A (if I nonempty; if I empty M = 1)
  have hR_t_nonneg : 0 ≤ R_t := by
    refine Finset.sum_nonneg fun i _ => ?_
    have h1 := (blaschke_tilted_parity_bound (hb0 i) (hb1 i) (mul_nonneg ht (hw i).le) (hact i) 0)
    exact mul_nonneg (hw i).le h1.2.1.le
  obtain ⟨M, hM1, hM_large⟩ : ∃ M : ℕ, 1 ≤ M ∧ ∀ i : I, R_t + A < (M : ℝ) * w i := by
    by_cases hne : (Finset.univ : Finset I).Nonempty
    · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ w hne
      let M : ℕ := Nat.floor ((R_t + A) / w i₀) + 2
      refine ⟨M, by omega, fun i => ?_⟩
      have h1 : (R_t + A) / w i₀ < (M : ℝ) := by
        have := Nat.lt_floor_add_one ((R_t + A) / w i₀)
        dsimp only [M]; push_cast; linarith
      have h2 : R_t + A < (M : ℝ) * w i₀ := (div_lt_iff₀ (hw i₀)).mp h1
      exact lt_of_lt_of_le h2 (mul_le_mul_of_nonneg_left (hi₀ i (Finset.mem_univ i)) (Nat.cast_nonneg M))
    · refine ⟨1, le_rfl, fun i => absurd ⟨i, Finset.mem_univ i⟩ hne⟩
  let F_k : Finset (I → Fin M) :=
    Finset.univ.filter fun k : I → Fin M => |∑ i : I, (k i : ℝ) * w i - R_t| ≤ A
  let c_k : (I → Fin M) → Cube I → ℂ := fun k x =>
    (∏ i : I, blaschkeCoeff (α i) (k i) * ((bit i x : ℂ) ^ (k i : ℕ))) *
    (∫ u : ℝ, (p u : ℂ) * Complex.exp (Complex.I * ((∑ i : I, (k i : ℝ) * w i - R_t) * u : ℝ)))
  -- Key finite-sum representation valid for any s : I → ℝ with 0 ≤ s i ≤ 1 (specifically s = 1 and s = r)
  have hrep : ∀ (s_rad : I → ℝ), (∀ i, 0 ≤ s_rad i ∧ s_rad i ≤ 1) → ∀ (x : Cube I) (y : ℝ),
      ∫ u : ℝ, (p u : ℂ) * Complex.exp (Complex.I * (-(R_t * u) : ℝ)) *
        ∏ i : I, blaschke (α i) (x i) ((s_rad i : ℂ) * Complex.exp (Complex.I * (w i * (u + y) : ℝ))) =
      ∑ k ∈ F_k, c_k k x * (∏ i : I, ((s_rad i : ℂ) ^ (k i : ℕ))) *
        Complex.exp (Complex.I * ((∑ i : I, (k i : ℝ) * w i) * y : ℝ)) := by
    intro s_rad hs_rad x y
    let S_seq : ℕ → ℝ → ℂ := fun N u =>
      (p u : ℂ) * Complex.exp (Complex.I * (-(R_t * u) : ℝ)) *
      ∏ i : I, ∑ m ∈ Finset.range N,
        blaschkeCoeff (α i) m * ((bit i x : ℂ) * ((s_rad i : ℂ) * Complex.exp (Complex.I * (w i * (u + y) : ℝ)))) ^ m
    let target : ℝ → ℂ := fun u =>
      (p u : ℂ) * Complex.exp (Complex.I * (-(R_t * u) : ℝ)) *
      ∏ i : I, blaschke (α i) (x i) ((s_rad i : ℂ) * Complex.exp (Complex.I * (w i * (u + y) : ℝ)))
    -- Dominated convergence as N → ∞
    let B_dom : ℝ := ∏ i : I, (2 / (1 - α i))
    have hB_dom_nonneg : 0 ≤ B_dom := Finset.prod_nonneg fun i _ => by
      have := hα1 i; positivity
    have hdom_bound : ∀ N : ℕ, ∀ u : ℝ, ‖S_seq N u‖ ≤ B_dom * p u := by
      intro N u
      dsimp only [S_seq]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp0 u),
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, norm_prod]
      have hple : ∏ i : I, ‖∑ m ∈ Finset.range N, blaschkeCoeff (α i) m *
            ((bit i x : ℂ) * ((s_rad i : ℂ) * Complex.exp (Complex.I * (w i * (u + y) : ℝ)))) ^ m‖ ≤ B_dom := by
        refine prod_le_prod_nonneg Finset.univ (fun _ _ => norm_nonneg _) fun i _ => ?_
        have hzn : ‖(s_rad i : ℂ) * Complex.exp (Complex.I * (w i * (u + y) : ℝ))‖ ≤ 1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hs_rad i).1,
            mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
          exact (hs_rad i).2
        exact norm_blaschke_partial_sum_le (hα0 i) (hα1 i) (x i) hzn N
      calc p u * ∏ i : I, ‖∑ m ∈ Finset.range N, blaschkeCoeff (α i) m *
              ((bit i x : ℂ) * ((s_rad i : ℂ) * Complex.exp (Complex.I * (w i * (u + y) : ℝ)))) ^ m‖
          ≤ p u * B_dom := mul_le_mul_of_nonneg_left hple (hp0 u)
        _ = B_dom * p u := mul_comm _ _
    have hpt_tendsto : ∀ u : ℝ, Tendsto (fun N => S_seq N u) atTop (nhds (target u)) := by
      intro u
      dsimp only [S_seq, target]
      refine Tendsto.const_mul _ ?_
      refine tendsto_finset_prod' Finset.univ _ _ fun i _ => ?_
      have hzn : ‖(s_rad i : ℂ) * Complex.exp (Complex.I * (w i * (u + y) : ℝ))‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hs_rad i).1,
          mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact (hs_rad i).2
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero_norm' (a := fun N => (1 - (α i) ^ 2) / (1 - α i) * (α i) ^ (N - 1)) ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
        simp only [bit]
        set z : ℂ := (s_rad i : ℂ) * Complex.exp (Complex.I * (w i * (u + y) : ℝ))
        have h1a2 : 0 ≤ 1 - (α i) ^ 2 := by nlinarith [hα0 i, hα1 i]
        rw [Real.norm_of_nonneg (norm_nonneg _), norm_sub_rev,
          blaschke_partial_sum_diff (hα0 i) (hα1 i) (x i) hzn N hN]
        have hden_ge : 1 - α i ≤ ‖1 + (α i : ℂ) * (sgn (x i) : ℂ) * z‖ := by
          have htri := norm_sub_norm_le (1 : ℂ) (-((α i : ℂ) * (sgn (x i) : ℂ) * z))
          simp only [sub_neg_eq_add, norm_one, norm_neg, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (hα0 i), Real.norm_eq_abs, abs_sgn, mul_one] at htri
          have h1 : α i * ‖z‖ ≤ α i := mul_le_of_le_one_right (hα0 i) hzn
          linarith
        have hnum_eq : ‖((1 - (α i) ^ 2 : ℝ) : ℂ) * ((sgn (x i) : ℂ) * z) *
            (-(α i : ℂ) * ((sgn (x i) : ℂ) * z)) ^ (N - 1)‖ =
            (1 - (α i) ^ 2) * ‖z‖ * (α i * ‖z‖) ^ (N - 1) := by
          simp only [norm_mul, norm_pow, norm_neg, Complex.norm_real,
            Real.norm_of_nonneg h1a2, Real.norm_of_nonneg (hα0 i),
            Real.norm_eq_abs, abs_sgn, one_mul]
        have hnum : (1 - (α i) ^ 2) * ‖z‖ * (α i * ‖z‖) ^ (N - 1) ≤
            (1 - (α i) ^ 2) * (α i) ^ (N - 1) := by
          have h1 : (α i * ‖z‖) ^ (N - 1) ≤ (α i) ^ (N - 1) :=
            pow_le_pow_left₀ (mul_nonneg (hα0 i) (norm_nonneg _))
              (mul_le_of_le_one_right (hα0 i) hzn) (N - 1)
          calc _ ≤ (1 - (α i) ^ 2) * 1 * (α i) ^ (N - 1) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hzn h1a2) h1
                  (pow_nonneg (mul_nonneg (hα0 i) (norm_nonneg _)) _) (mul_nonneg h1a2 zero_le_one)
            _ = (1 - (α i) ^ 2) * (α i) ^ (N - 1) := by ring
        rw [norm_div, hnum_eq]
        calc _ ≤ ((1 - (α i) ^ 2) * (α i) ^ (N - 1)) / (1 - α i) :=
              div_le_div₀ (mul_nonneg h1a2 (pow_nonneg (hα0 i) _)) hnum (by linarith [hα1 i]) hden_ge
          _ = (1 - (α i) ^ 2) / (1 - α i) * (α i) ^ (N - 1) := by ring
      · have h0 : Tendsto (fun N : ℕ => (α i) ^ (N - 1)) atTop (nhds 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (hα0 i) (hα1 i)).comp
            (tendsto_sub_atTop_nat 1)
        simpa using h0.const_mul ((1 - (α i) ^ 2) / (1 - α i))
    have hS_meas : ∀ N : ℕ, AEStronglyMeasurable (S_seq N) volume := fun N => by
      have h1 : AEStronglyMeasurable (fun u : ℝ => (p u : ℂ)) volume :=
        hp_int.ofReal.aestronglyMeasurable
      have hcont : Continuous (fun u : ℝ =>
          Complex.exp (Complex.I * (-(R_t * u) : ℝ)) *
          ∏ i : I, ∑ m ∈ Finset.range N,
            blaschkeCoeff (α i) m *
              ((bit i x : ℂ) * ((s_rad i : ℂ) * Complex.exp (Complex.I * (w i * (u + y) : ℝ)))) ^ m) := by
        fun_prop
      have heq : S_seq N = fun u => (p u : ℂ) *
          (Complex.exp (Complex.I * (-(R_t * u) : ℝ)) *
          ∏ i : I, ∑ m ∈ Finset.range N,
            blaschkeCoeff (α i) m *
              ((bit i x : ℂ) * ((s_rad i : ℂ) * Complex.exp (Complex.I * (w i * (u + y) : ℝ)))) ^ m) := by
        ext u; dsimp only [S_seq]; ring
      rw [heq]; exact h1.mul hcont.aestronglyMeasurable
    have hint_tendsto := tendsto_integral_of_dominated_convergence (fun u => B_dom * p u)
      hS_meas (hp_int.const_mul B_dom) (fun N => ae_of_all _ (hdom_bound N))
      (ae_of_all _ hpt_tendsto)
    -- For every N ≥ M, ∫ S_seq N equals the finite sum over F_k
    have hconst : ∀ N : ℕ, M ≤ N →
        ∫ u : ℝ, S_seq N u =
          ∑ k ∈ F_k, c_k k x * (∏ i : I, ((s_rad i : ℂ) ^ (k i : ℕ))) *
            Complex.exp (Complex.I * ((∑ i : I, (k i : ℝ) * w i) * y : ℝ)) := by
      intro N hMN
      -- Expand ∏_i ∑_{m < N} using Fintype.prod_sum over k : I → Fin N
      have hexp_N : ∀ u : ℝ, S_seq N u =
          ∑ k : I → Fin N,
            ((∏ i : I, blaschkeCoeff (α i) (k i) * ((bit i x : ℂ) ^ (k i : ℕ))) *
             (∏ i : I, ((s_rad i : ℂ) ^ (k i : ℕ))) *
             Complex.exp (Complex.I * ((∑ i : I, (k i : ℝ) * w i) * y : ℝ))) *
            ((p u : ℂ) * Complex.exp (Complex.I * ((∑ i : I, (k i : ℝ) * w i - R_t) * u : ℝ))) := by
        intro u
        dsimp only [S_seq]
        have h1 : ∀ i : I, ∑ m ∈ Finset.range N,
              blaschkeCoeff (α i) m *
                ((bit i x : ℂ) * ((s_rad i : ℂ) * Complex.exp (Complex.I * (w i * (u + y) : ℝ)))) ^ m =
            ∑ m : Fin N, blaschkeCoeff (α i) m *
                ((bit i x : ℂ) * ((s_rad i : ℂ) * Complex.exp (Complex.I * (w i * (u + y) : ℝ)))) ^ (m : ℕ) :=
          fun i => (Fin.sum_univ_eq_sum_range _ N).symm
        simp_rw [h1, Fintype.prod_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp_rw [mul_pow, Finset.prod_mul_distrib]
        have hexp_prod : ∏ i : I, Complex.exp (Complex.I * (w i * (u + y) : ℝ)) ^ (k i : ℕ) =
            Complex.exp (Complex.I * ((∑ i : I, (k i : ℝ) * w i) * u : ℝ)) *
            Complex.exp (Complex.I * ((∑ i : I, (k i : ℝ) * w i) * y : ℝ)) := by
          simp_rw [← Complex.exp_nat_mul, ← Complex.exp_sum, ← Complex.exp_add]
          congr 1
          have h1 : ∀ i : I, ((k i : ℕ) : ℂ) * (Complex.I * ((w i * (u + y) : ℝ) : ℂ)) =
              Complex.I * (((k i : ℝ) * w i : ℝ) : ℂ) * (u : ℂ) +
              Complex.I * (((k i : ℝ) * w i : ℝ) : ℂ) * (y : ℂ) := fun i => by push_cast; ring
          simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
          push_cast; ring
        rw [hexp_prod]
        have hexp_u : Complex.exp (Complex.I * (-(R_t * u) : ℝ)) *
            Complex.exp (Complex.I * ((∑ i : I, (k i : ℝ) * w i) * u : ℝ)) =
            Complex.exp (Complex.I * ((∑ i : I, (k i : ℝ) * w i - R_t) * u : ℝ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        calc (p u : ℂ) * Complex.exp (Complex.I * (-(R_t * u) : ℝ)) *
              ((∏ i, blaschkeCoeff (α i) (k i)) *
                ((∏ i, (bit i x : ℂ) ^ (k i : ℕ)) *
                  ((∏ i, (s_rad i : ℂ) ^ (k i : ℕ)) *
                    (Complex.exp (Complex.I * ((∑ i, (k i : ℝ) * w i) * u : ℝ)) *
                     Complex.exp (Complex.I * ((∑ i, (k i : ℝ) * w i) * y : ℝ))))))
            = ((∏ i, blaschkeCoeff (α i) (k i)) * (∏ i, (bit i x : ℂ) ^ (k i : ℕ))) *
              (∏ i, (s_rad i : ℂ) ^ (k i : ℕ)) *
              Complex.exp (Complex.I * ((∑ i, (k i : ℝ) * w i) * y : ℝ)) *
              ((p u : ℂ) * (Complex.exp (Complex.I * (-(R_t * u) : ℝ)) *
                Complex.exp (Complex.I * ((∑ i, (k i : ℝ) * w i) * u : ℝ)))) := by ring
          _ = _ := by rw [hexp_u]
      have hint_k : ∀ k : I → Fin N,
          Integrable (fun u : ℝ =>
            ((∏ i : I, blaschkeCoeff (α i) (k i) * ((bit i x : ℂ) ^ (k i : ℕ))) *
             (∏ i : I, ((s_rad i : ℂ) ^ (k i : ℕ))) *
             Complex.exp (Complex.I * ((∑ i : I, (k i : ℝ) * w i) * y : ℝ))) *
            ((p u : ℂ) * Complex.exp (Complex.I * ((∑ i : I, (k i : ℝ) * w i - R_t) * u : ℝ)))) := by
        intro k
        refine Integrable.const_mul ?_ _
        refine hp_int.mono' (hp_int.ofReal.aestronglyMeasurable.mul
          (Continuous.aestronglyMeasurable (by fun_prop))) (ae_of_all _ fun u => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp0 u),
          mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
      simp_rw [hexp_N]
      rw [← (integral_finset_sum_eq Finset.univ _ fun k _ => hint_k k).2]
      simp_rw [integral_const_mul]
      -- Terms outside F_k vanish by hp_band; terms inside F_k have k i < M by hM_large
      let emb : (I → Fin M) → (I → Fin N) := fun k i => ⟨(k i).1, lt_of_lt_of_le (k i).2 hMN⟩
      have hemb_inj : Function.Injective emb := by
        intro k₁ k₂ h; ext i; exact congrArg (fun f => (f i).1) h
      have hvan_N : ∀ k : I → Fin N, k ∉ F_k.image emb →
          ((∏ i : I, blaschkeCoeff (α i) (k i) * ((bit i x : ℂ) ^ (k i : ℕ))) *
           (∏ i : I, ((s_rad i : ℂ) ^ (k i : ℕ))) *
           Complex.exp (Complex.I * ((∑ i : I, (k i : ℝ) * w i) * y : ℝ))) *
          ∫ u : ℝ, (p u : ℂ) * Complex.exp (Complex.I * ((∑ i : I, (k i : ℝ) * w i - R_t) * u : ℝ)) = 0 := by
        intro k hk
        suffices hgt : A < |∑ i : I, (k i : ℝ) * w i - R_t| by
          rw [hp_band _ hgt, mul_zero]
        by_contra hle
        have hle' : |∑ i : I, (k i : ℝ) * w i - R_t| ≤ A := not_lt.mp hle
        have hltM : ∀ i : I, (k i : ℕ) < M := by
          intro i
          by_contra hge
          have hge' : M ≤ (k i : ℕ) := not_lt.mp hge
          have h1 : R_t + A < (k i : ℝ) * w i :=
            lt_of_lt_of_le (hM_large i) (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hge') (hw i).le)
          have h2 : (k i : ℝ) * w i ≤ ∑ j : I, (k j : ℝ) * w j :=
            Finset.single_le_sum (f := fun j : I => ((k j : ℕ) : ℝ) * w j)
              (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hw j).le) (Finset.mem_univ i)
          have h3 := (abs_le.mp hle').2
          linarith
        let k0 : I → Fin M := fun i => ⟨(k i).1, hltM i⟩
        have hk0 : k0 ∈ F_k := by
          simp only [F_k, Finset.mem_filter, Finset.mem_univ, true_and]; exact hle'
        exact hk (Finset.mem_image.mpr ⟨k0, hk0, by ext i; rfl⟩)
      rw [← Finset.sum_subset (Finset.subset_univ (F_k.image emb)) (fun k _ hk => hvan_N k hk),
        Finset.sum_image (fun _ _ _ _ h => hemb_inj h)]
      refine Finset.sum_congr rfl fun k _ => by dsimp only [c_k, emb]; ring
    exact tendsto_nhds_unique hint_tendsto
      (tendsto_const_nhds.congr' (by filter_upwards [Filter.eventually_ge_atTop M] with N hN; exact (hconst N hN).symm))
  -- Apply norm_sum_cexp_neg_le to bound ‖Φ x‖ ≤ exp(-t (R_t - A))
  have hΦ_bound : ∀ x : Cube I, ‖Φ x‖ ≤ Real.exp (-(t * (R_t - A))) := by
    intro x
    by_cases ht0 : t = 0
    · subst ht0; simp only [zero_mul, neg_zero, Real.exp_zero]
      dsimp only [Φ]
      calc ‖∫ u : ℝ, (p u : ℂ) * Complex.exp (Complex.I * (-(R_t * u) : ℝ)) *
              ∏ i : I, blaschke (α i) (x i) ((r i : ℂ) * Complex.exp (Complex.I * (w i * u : ℝ)))‖
          ≤ ∫ u : ℝ, ‖(p u : ℂ) * Complex.exp (Complex.I * (-(R_t * u) : ℝ)) *
              ∏ i : I, blaschke (α i) (x i) ((r i : ℂ) * Complex.exp (Complex.I * (w i * u : ℝ)))‖ :=
            norm_integral_le_integral_norm _
        _ = ∫ u : ℝ, p u := by
            congr 1; ext u
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp0 u),
              mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, norm_prod]
            have h1 : ∏ i : I, ‖blaschke (α i) (x i) ((r i : ℂ) * Complex.exp (Complex.I * (w i * u : ℝ)))‖ = 1 :=
              Finset.prod_eq_one fun i _ => blaschke_norm_eq_one (hα0 i) (hα1 i) (x i) (by
                have hri : (r i : ℂ) = 1 := by simp [r]
                rw [hri, one_mul, mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I _)
            rw [h1, mul_one]
        _ = 1 := hp_one
    · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      have hrep_r := hrep r (fun i => ⟨(hr_pos i).le, hr_le i⟩) x 0
      simp only [add_zero, mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one] at hrep_r
      have hrep_1 : ∀ y : ℝ,
          ‖∑ k ∈ F_k, c_k k x * Complex.exp (Complex.I * ((∑ i : I, (k i : ℝ) * w i - (R_t - A)) * y : ℝ))‖ ≤ 1 := by
        intro y
        have h1 := hrep (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩) x y
        simp only [Complex.ofReal_one, one_pow, Finset.prod_const_one, mul_one] at h1
        have hshift : ∑ k ∈ F_k, c_k k x *
              Complex.exp (Complex.I * ((∑ i : I, (k i : ℝ) * w i - (R_t - A)) * y : ℝ)) =
            Complex.exp (Complex.I * (-((R_t - A) * y) : ℝ)) *
            ∑ k ∈ F_k, c_k k x * Complex.exp (Complex.I * ((∑ i : I, (k i : ℝ) * w i) * y : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
        rw [hshift, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul, ← h1]
        calc ‖∫ u : ℝ, (p u : ℂ) * Complex.exp (Complex.I * (-(R_t * u) : ℝ)) *
                ∏ i : I, blaschke (α i) (x i) ((1 : ℂ) * Complex.exp (Complex.I * (w i * (u + y) : ℝ)))‖
            ≤ ∫ u : ℝ, ‖(p u : ℂ) * Complex.exp (Complex.I * (-(R_t * u) : ℝ)) *
                ∏ i : I, blaschke (α i) (x i) ((1 : ℂ) * Complex.exp (Complex.I * (w i * (u + y) : ℝ)))‖ :=
              norm_integral_le_integral_norm _
          _ = ∫ u : ℝ, p u := by
              congr 1; ext u
              rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp0 u),
                mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, norm_prod]
              have h1' : ∏ i : I, ‖blaschke (α i) (x i) ((1 : ℂ) * Complex.exp (Complex.I * (w i * (u + y) : ℝ)))‖ = 1 :=
                Finset.prod_eq_one fun i _ => blaschke_norm_eq_one (hα0 i) (hα1 i) (x i) (by
                  rw [one_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I])
              rw [h1', mul_one]
          _ = 1 := hp_one
      have hω_nonneg : ∀ k ∈ F_k, 0 ≤ ∑ i : I, (k i : ℝ) * w i - (R_t - A) := by
        intro k hk
        simp only [F_k, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        linarith [(abs_le.mp hk).1]
      have hpoiss := norm_sum_cexp_neg_le F_k (fun k => c_k k x)
        (fun k => ∑ i : I, (k i : ℝ) * w i - (R_t - A)) hω_nonneg ht_pos hrep_1
      have hΦ_eq : Φ x = Complex.exp (-(t * (R_t - A) : ℝ)) *
          ∑ k ∈ F_k, c_k k x * Complex.exp (-(t * (∑ i : I, (k i : ℝ) * w i - (R_t - A)) : ℝ)) := by
        change ∫ u : ℝ, (p u : ℂ) * Complex.exp (Complex.I * (-(R_t * u) : ℝ)) *
          ∏ i : I, blaschke (α i) (x i) ((r i : ℂ) * Complex.exp (Complex.I * (w i * u : ℝ))) = _
        rw [hrep_r, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hprod_r : ∏ i : I, ((r i : ℂ) ^ (k i : ℕ)) =
            Complex.exp (-(t * (∑ i : I, (k i : ℝ) * w i) : ℝ)) := by
          dsimp only [r]
          simp_rw [Complex.ofReal_exp, ← Complex.exp_nat_mul, ← Complex.exp_sum]
          congr 1
          have h1 : ∀ i : I, ((k i : ℕ) : ℂ) * ((-(t * w i) : ℝ) : ℂ) =
              -(t : ℂ) * (((k i : ℝ) * w i : ℝ) : ℂ) := fun i => by push_cast; ring
          simp_rw [h1, ← Finset.mul_sum]; push_cast; ring
        rw [hprod_r, mul_left_comm, ← Complex.exp_add]
        congr 2; push_cast; ring
      rw [hΦ_eq, norm_mul, Complex.norm_exp]
      have hre : (-(t * (R_t - A) : ℝ) : ℂ).re = -(t * (R_t - A)) := Complex.ofReal_re _
      rw [hre]
      exact mul_le_of_le_one_right (Real.exp_pos _).le hpoiss
  -- Define g x := exp(t * (R_t - A)) * (Φ x).re
  let g : Cube I → ℝ := fun x => Real.exp (t * (R_t - A)) * (Φ x).re
  refine ⟨g, fun x => ?_, ?_, ?_⟩
  · dsimp only [g]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (t * (R_t - A)) * |(Φ x).re|
        ≤ Real.exp (t * (R_t - A)) * ‖Φ x‖ :=
          mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (Real.exp_pos _).le
      _ ≤ Real.exp (t * (R_t - A)) * Real.exp (-(t * (R_t - A))) :=
          mul_le_mul_of_nonneg_left (hΦ_bound x) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  · -- Degree bound HasWeightedDeg w (R_t + A) g
    intro J hJ
    unfold walshCoeff
    have hcoeff_Φ : unifAvg (fun x => Φ x * (walsh J x : ℂ)) = 0 := by
      have hrep_x : ∀ x : Cube I, Φ x = ∑ k ∈ F_k, c_k k x * (∏ i : I, ((r i : ℂ) ^ (k i : ℕ))) := by
        intro x
        have h1 := hrep r (fun i => ⟨(hr_pos i).le, hr_le i⟩) x 0
        simpa only [add_zero, mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one] using h1
      have hmul : (fun x : Cube I => Φ x * (walsh J x : ℂ)) =
          fun x => ∑ k ∈ F_k,
            ((∏ i : I, blaschkeCoeff (α i) (k i)) * (∏ i : I, ((r i : ℂ) ^ (k i : ℕ))) *
              ∫ u : ℝ, (p u : ℂ) * Complex.exp (Complex.I * ((∑ i : I, (k i : ℝ) * w i - R_t) * u : ℝ))) *
            ((walsh (Finset.univ.filter fun i => Odd (k i : ℕ)) x * walsh J x : ℝ) : ℂ) := by
        ext x; rw [hrep_x x, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [c_k]
        rw [Finset.prod_mul_distrib]
        have hbit_pow : ∏ i : I, (bit i x : ℂ) ^ (k i : ℕ) =
            (walsh (Finset.univ.filter fun i => Odd (k i : ℕ)) x : ℂ) := by
          unfold walsh
          rw [Complex.ofReal_prod]
          have : ∏ i : I, (bit i x : ℂ) ^ (k i : ℕ) =
              ∏ i : I, (if Odd (k i : ℕ) then (bit i x : ℂ) else 1) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            have hsq : (bit i x : ℂ) ^ 2 = 1 := by exact_mod_cast sgn_sq (x i)
            rcases Nat.even_or_odd (k i : ℕ) with ⟨m, hm⟩ | ⟨m, hm⟩
            · have hnot : ¬ Odd (k i : ℕ) := Nat.not_odd_iff_even.mpr ⟨m, hm⟩
              rw [ite_eq_right hnot, hm, ← two_mul, pow_mul, hsq, one_pow]
            · have hodd : Odd (k i : ℕ) := ⟨m, hm⟩
              rw [ite_eq_left hodd, hm, pow_add, pow_mul, hsq, one_pow, one_mul, pow_one]
          rw [this, Finset.prod_filter]
        rw [hbit_pow, Complex.ofReal_mul]; ring
      rw [hmul, unifAvg_sum]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hne : (Finset.univ.filter fun i => Odd (k i : ℕ)) ≠ J := by
        intro heq
        simp only [F_k, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        have hle1 : ∑ i ∈ J, w i ≤ ∑ i : I, (k i : ℝ) * w i := by
          rw [← heq]
          calc ∑ i ∈ Finset.univ.filter (fun i => Odd (k i : ℕ)), w i
              ≤ ∑ i ∈ Finset.univ.filter (fun i => Odd (k i : ℕ)), (k i : ℝ) * w i := by
                refine Finset.sum_le_sum fun i hi => ?_
                have hodd : Odd (k i : ℕ) := (Finset.mem_filter.mp hi).2
                have h1 : (1 : ℝ) ≤ (k i : ℝ) := by
                  have : 1 ≤ (k i : ℕ) := by rcases hodd with ⟨m, hm⟩; omega
                  exact_mod_cast this
                nlinarith [hw i]
            _ ≤ ∑ i : I, (k i : ℝ) * w i :=
                Finset.sum_le_univ_sum_of_nonneg fun i => mul_nonneg (Nat.cast_nonneg _) (hw i).le
        linarith [(abs_le.mp hk).2]
      have havg : unifAvg (fun x =>
          ((∏ i : I, blaschkeCoeff (α i) (k i)) * (∏ i : I, ((r i : ℂ) ^ (k i : ℕ))) *
            ∫ u : ℝ, (p u : ℂ) * Complex.exp (Complex.I * ((∑ i : I, (k i : ℝ) * w i - R_t) * u : ℝ))) *
          ((walsh (Finset.univ.filter fun i => Odd (k i : ℕ)) x * walsh J x : ℝ) : ℂ)) = 0 := by
        unfold unifAvg
        rw [← Finset.mul_sum, Complex.real_smul]
        have hsum0 : ∑ x : Cube I, ((walsh (Finset.univ.filter fun i => Odd (k i : ℕ)) x * walsh J x : ℝ) : ℂ) = 0 := by
          rw [← Complex.ofReal_sum]
          have hreal := walsh_orthog (Finset.univ.filter fun i => Odd (k i : ℕ)) J
          rw [ite_eq_right hne] at hreal
          unfold unifAvg at hreal
          simp only [smul_eq_mul] at hreal
          have hsum_r : ∑ x : Cube I, walsh (Finset.univ.filter fun i => Odd (k i : ℕ)) x * walsh J x = 0 :=
            (mul_eq_zero.mp hreal).resolve_left (inv_ne_zero (card_cube_pos I).ne')
          rw [hsum_r, Complex.ofReal_zero]
        rw [hsum0, mul_zero, mul_zero]
      exact havg
    have hre : unifAvg (fun x => g x * walsh J x) =
        Real.exp (t * (R_t - A)) * (unifAvg (fun x => Φ x * (walsh J x : ℂ))).re := by
      dsimp only [g]
      have : (fun x => Real.exp (t * (R_t - A)) * (Φ x).re * walsh J x) =
          fun x => Real.exp (t * (R_t - A)) * (Φ x * (walsh J x : ℂ)).re := by
        ext x; simp [Complex.mul_re]; ring
      rw [this, unifAvg_mul_left]
      congr 1; unfold unifAvg
      simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, smul_eq_mul]
      congr 1
      change _ = Complex.reAddGroupHom (∑ x, _)
      rw [map_sum]
      refine Finset.sum_congr rfl fun x _ => by simp [Complex.mul_re]
    rw [hre, hcoeff_Φ, Complex.zero_re, mul_zero]
  · -- Lower bound on parity correlation
    have hexp_eq : unifAvg (fun x => prodDensity b x * walsh Finset.univ x * g x) =
        Real.exp (t * (R_t - A)) *
          (∫ u : ℝ, (p u : ℂ) * Complex.exp (Complex.I * (-(R_t * u) : ℝ)) *
            ∏ i : I, (((1 + b i : ℂ) * blaschke (α i) true ((r i : ℂ) * Complex.exp (Complex.I * (w i * u : ℝ))) -
              (1 - b i : ℂ) * blaschke (α i) false ((r i : ℂ) * Complex.exp (Complex.I * (w i * u : ℝ)))) / 2)).re := by
      -- Swap unifAvg and ∫_u
      have hint_x : ∀ x : Cube I, Integrable (fun u : ℝ =>
          ((prodDensity b x * walsh Finset.univ x : ℝ) : ℂ) *
          ((p u : ℂ) * Complex.exp (Complex.I * (-(R_t * u) : ℝ)) *
            ∏ i : I, blaschke (α i) (x i) ((r i : ℂ) * Complex.exp (Complex.I * (w i * u : ℝ))))) := by
        intro x
        refine Integrable.const_mul ?_ _
        have hcont : Continuous (fun u : ℝ =>
            Complex.exp (Complex.I * (-(R_t * u) : ℝ)) *
            ∏ i : I, blaschke (α i) (x i) ((r i : ℂ) * Complex.exp (Complex.I * (w i * u : ℝ)))) := by
          refine Continuous.mul (by fun_prop) (continuous_finset_prod' _ _ fun i _ => ?_)
          unfold blaschke
          refine Continuous.div (by fun_prop) (by fun_prop) fun u => ?_
          exact blaschke_den_ne_zero (hα0 i) (hα1 i) (x i) (by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_pos i).le,
              mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr_le i)
        have hnorm_le : ∀ u : ℝ, ‖(p u : ℂ) * Complex.exp (Complex.I * (-(R_t * u) : ℝ)) *
            ∏ i : I, blaschke (α i) (x i) ((r i : ℂ) * Complex.exp (Complex.I * (w i * u : ℝ)))‖ ≤
            (∏ i : I, (2 / (1 - α i))) * p u := by
          intro u
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp0 u),
            mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, norm_prod]
          have h1 : ∏ i : I, ‖blaschke (α i) (x i) ((r i : ℂ) * Complex.exp (Complex.I * (w i * u : ℝ)))‖ ≤
              ∏ i : I, (2 / (1 - α i)) := by
            refine prod_le_prod_nonneg Finset.univ (fun _ _ => norm_nonneg _) fun i _ => ?_
            have hzn : ‖(r i : ℂ) * Complex.exp (Complex.I * (w i * u : ℝ))‖ ≤ 1 := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_pos i).le,
                mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr_le i
            unfold blaschke
            rw [norm_div]
            have hnum : ‖(α i : ℂ) + (sgn (x i) : ℂ) * ((r i : ℂ) * Complex.exp (Complex.I * (w i * u : ℝ)))‖ ≤ 2 := by
              calc _ ≤ ‖(α i : ℂ)‖ + ‖(sgn (x i) : ℂ) * ((r i : ℂ) * Complex.exp (Complex.I * (w i * u : ℝ)))‖ :=
                    norm_add_le _ _
                _ ≤ 1 + 1 := by
                    rw [Complex.norm_real, Real.norm_of_nonneg (hα0 i), norm_mul,
                      Complex.norm_real, Real.norm_eq_abs, abs_sgn, one_mul]
                    linarith [hα1 i]
                _ = 2 := by norm_num
            have hden_ge : 1 - α i ≤ ‖1 + (α i : ℂ) * (sgn (x i) : ℂ) *
                ((r i : ℂ) * Complex.exp (Complex.I * (w i * u : ℝ)))‖ := by
              have htri := norm_sub_norm_le (1 : ℂ)
                (-((α i : ℂ) * (sgn (x i) : ℂ) * ((r i : ℂ) * Complex.exp (Complex.I * (w i * u : ℝ)))))
              simp only [sub_neg_eq_add, norm_one, norm_neg, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (hα0 i), Real.norm_eq_abs, abs_sgn, mul_one] at htri
              have h1 : α i * ‖(r i : ℂ) * Complex.exp (Complex.I * (w i * u : ℝ))‖ ≤ α i :=
                mul_le_of_le_one_right (hα0 i) hzn
              have h2 : 1 - α i * ‖(r i : ℂ) * Complex.exp (Complex.I * (w i * u : ℝ))‖ ≤
                  ‖1 + (α i : ℂ) * (sgn (x i) : ℂ) * ((r i : ℂ) * Complex.exp (Complex.I * (w i * u : ℝ)))‖ := by
                simpa [mul_assoc] using htri
              linarith
            exact div_le_div₀ (by norm_num) hnum (by linarith [hα1 i]) hden_ge
          calc p u * _ ≤ p u * ∏ i : I, (2 / (1 - α i)) := mul_le_mul_of_nonneg_left h1 (hp0 u)
            _ = _ := mul_comm _ _
        have hmeas : AEStronglyMeasurable (fun u : ℝ =>
            (p u : ℂ) * Complex.exp (Complex.I * (-(R_t * u) : ℝ)) *
              ∏ i : I, blaschke (α i) (x i) ((r i : ℂ) * Complex.exp (Complex.I * (w i * u : ℝ)))) volume := by
          have heq : (fun u : ℝ => (p u : ℂ) * Complex.exp (Complex.I * (-(R_t * u) : ℝ)) *
              ∏ i : I, blaschke (α i) (x i) ((r i : ℂ) * Complex.exp (Complex.I * (w i * u : ℝ)))) =
              fun u => (p u : ℂ) * (Complex.exp (Complex.I * (-(R_t * u) : ℝ)) *
              ∏ i : I, blaschke (α i) (x i) ((r i : ℂ) * Complex.exp (Complex.I * (w i * u : ℝ)))) := by
            ext u; ring
          rw [heq]; exact hp_int.ofReal.aestronglyMeasurable.mul hcont.aestronglyMeasurable
        exact (hp_int.const_mul (∏ i : I, (2 / (1 - α i)))).mono' hmeas (ae_of_all _ hnorm_le)
      have havg_C : unifAvg (fun x => ((prodDensity b x * walsh Finset.univ x : ℝ) : ℂ) * Φ x) =
          ∫ u : ℝ, (p u : ℂ) * Complex.exp (Complex.I * (-(R_t * u) : ℝ)) *
            ∏ i : I, (((1 + b i : ℂ) * blaschke (α i) true ((r i : ℂ) * Complex.exp (Complex.I * (w i * u : ℝ))) -
              (1 - b i : ℂ) * blaschke (α i) false ((r i : ℂ) * Complex.exp (Complex.I * (w i * u : ℝ)))) / 2) := by
        unfold unifAvg
        simp_rw [show ∀ x, ((prodDensity b x * walsh Finset.univ x : ℝ) : ℂ) * Φ x =
          ∫ u : ℝ, ((prodDensity b x * walsh Finset.univ x : ℝ) : ℂ) *
            ((p u : ℂ) * Complex.exp (Complex.I * (-(R_t * u) : ℝ)) *
              ∏ i : I, blaschke (α i) (x i) ((r i : ℂ) * Complex.exp (Complex.I * (w i * u : ℝ)))) from
          fun x => (integral_const_mul _ _).symm]
        rw [(integral_finset_sum_eq Finset.univ _ fun x _ => hint_x x).2, ← integral_smul]
        congr 1; ext u
        have hfact : ((Fintype.card (Cube I) : ℝ)⁻¹ : ℝ) •
            ∑ x : Cube I, ((prodDensity b x * walsh Finset.univ x : ℝ) : ℂ) *
              ((p u : ℂ) * Complex.exp (Complex.I * (-(R_t * u) : ℝ)) *
                ∏ i : I, blaschke (α i) (x i) ((r i : ℂ) * Complex.exp (Complex.I * (w i * u : ℝ)))) =
            (p u : ℂ) * Complex.exp (Complex.I * (-(R_t * u) : ℝ)) *
              unifAvg (fun x : Cube I =>
                ∏ i : I, (((1 + b i * sgn (x i)) * sgn (x i) : ℝ) : ℂ) *
                  blaschke (α i) (x i) ((r i : ℂ) * Complex.exp (Complex.I * (w i * u : ℝ)))) := by
          unfold unifAvg
          rw [mul_smul_comm, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun x _ => ?_
          unfold prodDensity walsh
          rw [Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
          have : ∏ i : I, ((1 + b i * bit i x : ℝ) : ℂ) * (bit i x : ℂ) *
              blaschke (α i) (x i) ((r i : ℂ) * Complex.exp (Complex.I * (w i * u : ℝ))) =
              ∏ i : I, (((1 + b i * sgn (x i)) * sgn (x i) : ℝ) : ℂ) *
                blaschke (α i) (x i) ((r i : ℂ) * Complex.exp (Complex.I * (w i * u : ℝ))) :=
            Finset.prod_congr rfl fun i _ => by push_cast; rfl
          rw [← this]; simp_rw [Finset.prod_mul_distrib]; ring
        rw [hfact, unifAvg_prod_factor (R := ℂ) (fun i c =>
          (((1 + b i * sgn c) * sgn c : ℝ) : ℂ) *
            blaschke (α i) c ((r i : ℂ) * Complex.exp (Complex.I * (w i * u : ℝ))))]
        congr 1; refine Finset.prod_congr rfl fun i _ => ?_
        simp only [sgn, Complex.real_smul]; push_cast; ring
      dsimp only [g]
      have hreal : unifAvg (fun x => prodDensity b x * walsh Finset.univ x * (Real.exp (t * (R_t - A)) * (Φ x).re)) =
          Real.exp (t * (R_t - A)) * (unifAvg (fun x => ((prodDensity b x * walsh Finset.univ x : ℝ) : ℂ) * Φ x)).re := by
        have : (fun x => prodDensity b x * walsh Finset.univ x * (Real.exp (t * (R_t - A)) * (Φ x).re)) =
            fun x => Real.exp (t * (R_t - A)) * (((prodDensity b x * walsh Finset.univ x : ℝ) : ℂ) * Φ x).re := by
          ext x; simp [Complex.mul_re]; ring
        rw [this, unifAvg_mul_left]; congr 1
        unfold unifAvg
        simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, smul_eq_mul]
        congr 1; change _ = Complex.reAddGroupHom (∑ x, _); rw [map_sum]
        refine Finset.sum_congr rfl fun x _ => by simp [Complex.mul_re]
      rw [hreal, havg_C]
    rw [hexp_eq, mul_assoc]
    have hG_pos : 0 < G := Finset.prod_pos fun i _ =>
      (blaschke_tilted_parity_bound (hb0 i) (hb1 i) (mul_nonneg ht (hw i).le) (hact i) 0).1
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    -- Compare the integral with G * ∫ p(u) du = G
    let Ψ : ℝ → ℂ := fun u =>
      Complex.exp (Complex.I * (-(R_t * u) : ℝ)) *
      ∏ i : I, (((1 + b i : ℂ) * blaschke (α i) true ((r i : ℂ) * Complex.exp (Complex.I * (w i * u : ℝ))) -
        (1 - b i : ℂ) * blaschke (α i) false ((r i : ℂ) * Complex.exp (Complex.I * (w i * u : ℝ)))) / 2)
    have hΨ_diff : ∀ u : ℝ, ‖Ψ u - (G : ℂ)‖ ≤ G * (V_t * u ^ 2 / 2) := by
      intro u
      -- Divide out G_i i and telescope with norm_prod_sub_prod_le
      have hG_i_pos : ∀ i : I, 0 < G_i i := fun i =>
        (blaschke_tilted_parity_bound (hb0 i) (hb1 i) (mul_nonneg ht (hw i).le) (hact i) 0).1
      have hfact_sub : Ψ u - (G : ℂ) =
          (G : ℂ) * Complex.exp (Complex.I * (-(R_t * u) : ℝ)) *
          ((∏ i : I, (((1 + b i : ℂ) * blaschke (α i) true ((r i : ℂ) * Complex.exp (Complex.I * (w i * u : ℝ))) -
              (1 - b i : ℂ) * blaschke (α i) false ((r i : ℂ) * Complex.exp (Complex.I * (w i * u : ℝ)))) / 2 / (G_i i : ℂ))) -
           ∏ i : I, Complex.exp (Complex.I * (w i * q_i i * u : ℝ))) := by
        rw [mul_sub, mul_assoc (G : ℂ), mul_assoc (G : ℂ), Complex.ofReal_prod]
        have h1 : (∏ i : I, (G_i i : ℂ)) * (Complex.exp (Complex.I * (-(R_t * u) : ℝ)) *
            ∏ i : I, (((1 + b i : ℂ) *
              blaschke (α i) true ((r i : ℂ) * Complex.exp (Complex.I * (w i * u : ℝ))) -
            (1 - b i : ℂ) * blaschke (α i) false ((r i : ℂ) * Complex.exp (Complex.I * (w i * u : ℝ)))) / 2 / (G_i i : ℂ))) =
            Ψ u := by
          rw [mul_left_comm (∏ i, (G_i i : ℂ)), ← Finset.prod_mul_distrib]
          dsimp only [Ψ]; congr 1
          exact Finset.prod_congr rfl fun i _ =>
            mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hG_i_pos i).ne')
        have h2 : (∏ i : I, (G_i i : ℂ)) * (Complex.exp (Complex.I * (-(R_t * u) : ℝ)) *
            ∏ i : I, Complex.exp (Complex.I * (w i * q_i i * u : ℝ))) = (G : ℂ) := by
          rw [← Complex.exp_sum, ← Complex.exp_add, ← Complex.ofReal_prod]
          have hsum0 : Complex.I * ((-(R_t * u) : ℝ) : ℂ) +
              ∑ i : I, Complex.I * ((w i * q_i i * u : ℝ) : ℂ) = 0 := by
            rw [← Finset.mul_sum]; dsimp only [R_t]; push_cast
            have : ∑ i : I, (w i : ℂ) * (q_i i : ℂ) * (u : ℂ) =
                (∑ i : I, (w i : ℂ) * (q_i i : ℂ)) * (u : ℂ) := (Finset.sum_mul _ _ _).symm
            rw [this]; ring
          rw [hsum0, Complex.exp_zero, mul_one]
        rw [h1, h2, Complex.ofReal_prod]
      rw [hfact_sub, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hG_pos.le,
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
      refine mul_le_mul_of_nonneg_left ?_ hG_pos.le
      -- Show each factor has norm ≤ 1 (since |ψ_i / G_i| = |(1-k_i) + k_i φ_i| ≤ (1-k_i) + k_i = 1)
      have hle1 : ∀ i : I,
          ‖((1 + b i : ℂ) * blaschke (α i) true ((r i : ℂ) * Complex.exp (Complex.I * (w i * u : ℝ))) -
            (1 - b i : ℂ) * blaschke (α i) false ((r i : ℂ) * Complex.exp (Complex.I * (w i * u : ℝ)))) / 2 / (G_i i : ℂ)‖ ≤ 1 := by
        intro i
        have hbt := blaschke_tilted_parity_bound (hb0 i) (hb1 i) (mul_nonneg ht (hw i).le) (hact i) (w i * u)
        have hs_pos : 0 < coordS b i := Real.sqrt_pos.mpr (by nlinarith [hb0 i, hb1 i])
        have ha0i : 0 ≤ a i := div_nonneg (hb0 i) (by linarith)
        have hφ1 : ‖((1 + b i : ℂ) * blaschke (a i) true (Complex.exp (Complex.I * (w i * u : ℝ))) -
            (1 - b i : ℂ) * blaschke (a i) false (Complex.exp (Complex.I * (w i * u : ℝ)))) / 2‖ ≤ 1 := by
          have ha1i : a i < 1 := by
            dsimp only [a]; rw [div_lt_one (by linarith)]; linarith [hb1 i]
          have he1 : ‖Complex.exp (Complex.I * (w i * u : ℝ))‖ = 1 := by
            rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
          rw [norm_div, Complex.norm_two]
          have htri := norm_sub_le
            ((1 + b i : ℂ) * blaschke (a i) true (Complex.exp (Complex.I * (w i * u : ℝ))))
            ((1 - b i : ℂ) * blaschke (a i) false (Complex.exp (Complex.I * (w i * u : ℝ))))
          rw [norm_mul, norm_mul, blaschke_norm_eq_one ha0i ha1i true he1,
            blaschke_norm_eq_one ha0i ha1i false he1, mul_one, mul_one] at htri
          have hn1 : ‖(1 + b i : ℂ)‖ = 1 + b i := by
            have : (1 + b i : ℂ) = ((1 + b i : ℝ) : ℂ) := by push_cast; rfl
            rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith [hb0 i])]
          have hn2 : ‖(1 - b i : ℂ)‖ = 1 - b i := by
            have : (1 - b i : ℂ) = ((1 - b i : ℝ) : ℂ) := by push_cast; rfl
            rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith [hb1 i])]
          rw [hn1, hn2] at htri; linarith
        -- Use blaschke_tilted_identity to relate to (1-k_i) + k_i φ_i
        have he_n : ‖Complex.exp (Complex.I * (w i * u : ℝ))‖ ≤ 1 := by
          rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
        rw [blaschke_tilted_identity ha0i (hr_pos i) (hr_le i) (hact i) true he_n,
          blaschke_tilted_identity ha0i (hr_pos i) (hr_le i) (hact i) false he_n]
        have hs_sq : (coordS b i) ^ 2 = 1 - (b i) ^ 2 := Real.sq_sqrt (by nlinarith [hb0 i, hb1 i])
        have h1a2 : 1 + (a i) ^ 2 = 2 / (1 + coordS b i) := by
          dsimp only [a]; field_simp [(by linarith : 1 + coordS b i ≠ 0)]; nlinarith [hs_sq]
        have h1ma2 : 1 - (a i) ^ 2 = 2 * coordS b i / (1 + coordS b i) := by
          dsimp only [a]; field_simp [(by linarith : 1 + coordS b i ≠ 0)]; nlinarith [hs_sq]
        have hGi_eq : G_i i = ((r i) ^ 2 + (a i) ^ 2) / (r i * (1 + (a i) ^ 2)) := by
          dsimp only [G_i, r]
          rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg, h1a2]
          have ha2 : (a i) ^ 2 = (1 - coordS b i) / (1 + coordS b i) := by
            dsimp only [a]; field_simp [(by linarith : 1 + coordS b i ≠ 0)]; nlinarith [hs_sq]
          rw [ha2]; field_simp [(by linarith : 1 + coordS b i ≠ 0), (Real.exp_pos (t * w i)).ne']; ring
        have hqi_eq : q_i i = ((r i) ^ 2 - (a i) ^ 2) / ((r i) ^ 2 + (a i) ^ 2) := by
          have ha2 : (a i) ^ 2 = (1 - coordS b i) / (1 + coordS b i) := by
            dsimp only [a]; field_simp [(by linarith : 1 + coordS b i ≠ 0)]; nlinarith [hs_sq]
          have hnum : coordS b i * Real.cosh (t * w i) - Real.sinh (t * w i) =
              ((r i) ^ 2 - (a i) ^ 2) / (r i * (1 + (a i) ^ 2)) := by
            dsimp only [r]
            rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg, h1a2, ha2]
            field_simp [(by linarith : 1 + coordS b i ≠ 0), (Real.exp_pos (t * w i)).ne']; ring
          dsimp only [q_i]; rw [hnum, hGi_eq]
          field_simp [(hr_pos i).ne', (by positivity : 1 + (a i) ^ 2 ≠ 0),
            (by positivity : (r i) ^ 2 + (a i) ^ 2 ≠ 0)]
        have hGk : G_i i * k_i i = ((r i) ^ 2 - (a i) ^ 2) / (r i * (1 - (a i) ^ 2)) := by
          dsimp only [k_i]; rw [hGi_eq, hqi_eq]
          have hs' : coordS b i = (1 - (a i) ^ 2) / (1 + (a i) ^ 2) := by
            rw [h1a2, h1ma2]; field_simp [(by linarith : 1 + coordS b i ≠ 0)]
          rw [hs']
          have h1ma2p : 1 - (a i) ^ 2 ≠ 0 := by
            rw [h1ma2]; exact div_ne_zero (by positivity) (by linarith)
          field_simp [(hr_pos i).ne', (by positivity : 1 + (a i) ^ 2 ≠ 0), h1ma2p,
            (by positivity : (r i) ^ 2 + (a i) ^ 2 ≠ 0)]
        have hG1k : G_i i * (1 - k_i i) = a i * (1 - (r i) ^ 2) * b i / (r i * (1 - (a i) ^ 2)) := by
          have hb_eq : b i = 2 * a i / (1 + (a i) ^ 2) := by
            rw [h1a2]; dsimp only [a]; field_simp [(by linarith : 1 + coordS b i ≠ 0)]
          rw [mul_sub, mul_one, hGk, hGi_eq, hb_eq]
          have h1ma2p : 1 - (a i) ^ 2 ≠ 0 := by
            rw [h1ma2]; exact div_ne_zero (by positivity) (by linarith)
          field_simp [(hr_pos i).ne', (by positivity : 1 + (a i) ^ 2 ≠ 0), h1ma2p]; ring
        have heq_i : ((1 + (b i : ℂ)) * ((((a i * (1 - (r i) ^ 2) : ℝ) : ℂ) +
              ((r i ^ 2 - (a i) ^ 2 : ℝ) : ℂ) * blaschke (a i) true (Complex.exp (Complex.I * (w i * u : ℝ)))) /
              ((r i * (1 - (a i) ^ 2) : ℝ) : ℂ)) -
            (1 - (b i : ℂ)) * ((((a i * (1 - (r i) ^ 2) : ℝ) : ℂ) +
              ((r i ^ 2 - (a i) ^ 2 : ℝ) : ℂ) * blaschke (a i) false (Complex.exp (Complex.I * (w i * u : ℝ)))) /
              ((r i * (1 - (a i) ^ 2) : ℝ) : ℂ))) / 2 / (G_i i : ℂ) =
            ((1 - k_i i : ℝ) : ℂ) + (k_i i : ℂ) *
              (((1 + (b i : ℂ)) * blaschke (a i) true (Complex.exp (Complex.I * (w i * u : ℝ))) -
                (1 - (b i : ℂ)) * blaschke (a i) false (Complex.exp (Complex.I * (w i * u : ℝ)))) / 2) := by
          have hdenC : ((r i * (1 - (a i) ^ 2) : ℝ) : ℂ) ≠ 0 := by
            apply Complex.ofReal_ne_zero.mpr
            rw [h1ma2]; positivity
          have hGiC : (G_i i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hG_i_pos i).ne'
          have hGkC : (G_i i : ℂ) * (k_i i : ℂ) = ((r i ^ 2 - (a i) ^ 2 : ℝ) : ℂ) / ((r i * (1 - (a i) ^ 2) : ℝ) : ℂ) := by
            exact_mod_cast hGk
          have hG1kC : (G_i i : ℂ) * ((1 - k_i i : ℝ) : ℂ) =
              ((a i * (1 - (r i) ^ 2) : ℝ) : ℂ) * (b i : ℂ) / ((r i * (1 - (a i) ^ 2) : ℝ) : ℂ) := by
            exact_mod_cast hG1k
          rw [div_eq_iff hGiC]
          calc _ = ((a i * (1 - (r i) ^ 2) : ℝ) : ℂ) * (b i : ℂ) / ((r i * (1 - (a i) ^ 2) : ℝ) : ℂ) +
                ((r i ^ 2 - (a i) ^ 2 : ℝ) : ℂ) / ((r i * (1 - (a i) ^ 2) : ℝ) : ℂ) *
                  (((1 + (b i : ℂ)) * blaschke (a i) true (Complex.exp (Complex.I * (w i * u : ℝ))) -
                    (1 - (b i : ℂ)) * blaschke (a i) false (Complex.exp (Complex.I * (w i * u : ℝ)))) / 2) := by
                field_simp [hdenC]; ring
            _ = _ := by rw [← hG1kC, ← hGkC]; ring
        rw [heq_i]
        have hk0 : 0 ≤ k_i i := div_nonneg hbt.2.1.le hs_pos.le
        have hk1 : k_i i ≤ 1 := (div_le_one hs_pos).mpr hbt.2.2.1
        calc _ ≤ ‖((1 - k_i i : ℝ) : ℂ)‖ + ‖(k_i i : ℂ) * _‖ := norm_add_le _ _
          _ ≤ (1 - k_i i) + k_i i * 1 := by
              rw [Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_mul,
                Complex.norm_real, Real.norm_of_nonneg hk0]
              exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hφ1 hk0)
          _ = 1 := by ring
      have htele := norm_prod_sub_prod_le Finset.univ
        (fun i => ((1 + b i : ℂ) * blaschke (α i) true ((r i : ℂ) * Complex.exp (Complex.I * (w i * u : ℝ))) -
          (1 - b i : ℂ) * blaschke (α i) false ((r i : ℂ) * Complex.exp (Complex.I * (w i * u : ℝ)))) / 2 / (G_i i : ℂ))
        (fun i => Complex.exp (Complex.I * (w i * q_i i * u : ℝ)))
        (fun i _ => hle1 i)
        (fun i _ => by rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I])
      refine htele.trans ?_
      have hsum_eq : V_t * u ^ 2 / 2 = ∑ i : I, (k_i i - (q_i i) ^ 2) * (w i * u) ^ 2 / 2 := by
        dsimp only [V_t]; rw [Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsum_eq]
      refine Finset.sum_le_sum fun i _ => ?_
      have hbt := blaschke_tilted_parity_bound (hb0 i) (hb1 i) (mul_nonneg ht (hw i).le) (hact i) (w i * u)
      have hdiv_eq : ((1 + b i : ℂ) * blaschke (α i) true ((r i : ℂ) * Complex.exp (Complex.I * (w i * u : ℝ))) -
          (1 - b i : ℂ) * blaschke (α i) false ((r i : ℂ) * Complex.exp (Complex.I * (w i * u : ℝ)))) / 2 / (G_i i : ℂ) -
          Complex.exp (Complex.I * (w i * q_i i * u : ℝ)) =
          (((1 + b i : ℂ) * blaschke (α i) true ((r i : ℂ) * Complex.exp (Complex.I * (w i * u : ℝ))) -
            (1 - b i : ℂ) * blaschke (α i) false ((r i : ℂ) * Complex.exp (Complex.I * (w i * u : ℝ)))) / 2 -
            (G_i i : ℂ) * Complex.exp (Complex.I * (q_i i * (w i * u) : ℝ))) / (G_i i : ℂ) := by
        have hGiC : (G_i i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hG_i_pos i).ne'
        have hm : (w i * q_i i * u : ℝ) = q_i i * (w i * u) := by ring
        rw [hm, eq_div_iff hGiC, sub_mul, div_mul_cancel₀ _ hGiC, mul_comm _ (G_i i : ℂ)]
      rw [hdiv_eq, norm_div, Complex.norm_real, Real.norm_of_nonneg (hG_i_pos i).le]
      exact (div_le_iff₀ (hG_i_pos i)).mpr (by rw [mul_comm _ (G_i i)]; exact hbt.2.2.2)
    -- Integrate over u with p(u)
    have hdiff_int : ‖(∫ u : ℝ, (p u : ℂ) * Ψ u) - (G : ℂ)‖ ≤ G * (C_kern * V_t / (2 * A ^ 2)) := by
      have hG_int : (G : ℂ) = ∫ u : ℝ, (p u : ℂ) * (G : ℂ) := by
        rw [integral_mul_const]
        have h1 : ∫ u : ℝ, (p u : ℂ) = 1 := by
          have hcomm := Complex.ofRealCLM.integral_comp_comm hp_int
          simpa [Complex.ofRealCLM_apply, hp_one] using hcomm
        rw [h1, one_mul]
      have hint_Ψ : Integrable (fun u : ℝ => (p u : ℂ) * Ψ u) := by
        have hcont : Continuous Ψ := by
          dsimp only [Ψ]
          refine Continuous.mul (by fun_prop) (continuous_finset_prod' _ _ fun i _ => ?_)
          refine Continuous.div_const (Continuous.sub ?_ ?_) 2
          · refine Continuous.mul continuous_const ?_
            unfold blaschke
            exact Continuous.div (by fun_prop) (by fun_prop) fun u =>
              blaschke_den_ne_zero (hα0 i) (hα1 i) true (by
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_pos i).le,
                  mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr_le i)
          · refine Continuous.mul continuous_const ?_
            unfold blaschke
            exact Continuous.div (by fun_prop) (by fun_prop) fun u =>
              blaschke_den_ne_zero (hα0 i) (hα1 i) false (by
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_pos i).le,
                  mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr_le i)
        have hbound : ∀ u : ℝ, ‖(p u : ℂ) * Ψ u‖ ≤ (G + G * (V_t / 2) * u ^ 2) * p u := by
          intro u
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp0 u)]
          have h1 : ‖Ψ u‖ ≤ G + G * (V_t * u ^ 2 / 2) := by
            have := norm_sub_le (Ψ u - (G : ℂ)) (-(G : ℂ))
            simp only [sub_neg_eq_add, sub_add_cancel, norm_neg, Complex.norm_real,
              Real.norm_of_nonneg hG_pos.le] at this
            linarith [hΨ_diff u]
          have : (G + G * (V_t / 2) * u ^ 2) * p u = p u * (G + G * (V_t * u ^ 2 / 2)) := by ring
          rw [this]; exact mul_le_mul_of_nonneg_left h1 (hp0 u)
        have hdom : Integrable (fun u : ℝ => (G + G * (V_t / 2) * u ^ 2) * p u) := by
          have : (fun u : ℝ => (G + G * (V_t / 2) * u ^ 2) * p u) =
              fun u => G * p u + (G * (V_t / 2)) * (u ^ 2 * p u) := by ext u; ring
          rw [this]; exact (hp_int.const_mul G).add (hp_sq.const_mul _)
        exact hdom.mono' (hp_int.ofReal.aestronglyMeasurable.mul hcont.aestronglyMeasurable)
          (ae_of_all _ hbound)
      have hint_G : Integrable (fun u : ℝ => (p u : ℂ) * (G : ℂ)) := hp_int.ofReal.mul_const (G : ℂ)
      rw [hG_int, ← integral_sub hint_Ψ hint_G]
      have hV_nonneg : 0 ≤ V_t := by
        refine Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) ?_
        have hbt := blaschke_tilted_parity_bound (hb0 i) (hb1 i) (mul_nonneg ht (hw i).le) (hact i) 0
        have hs_pos : 0 < coordS b i := Real.sqrt_pos.mpr (by nlinarith [hb0 i, hb1 i])
        have hs_le : coordS b i ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [hb0 i])
        have : q_i i ^ 2 ≤ q_i i / coordS b i := by
          rw [le_div_iff₀ hs_pos]
          have hq0 : 0 ≤ q_i i := hbt.2.1.le
          have hq1 : q_i i ≤ 1 := hbt.2.2.1.trans hs_le
          have hq2 : q_i i ^ 2 * coordS b i ≤ q_i i ^ 2 := mul_le_of_le_one_right (sq_nonneg _) hs_le
          have hq_sq : q_i i ^ 2 ≤ q_i i := by nlinarith
          linarith
        linarith
      calc ‖∫ u : ℝ, ((p u : ℂ) * Ψ u - (p u : ℂ) * (G : ℂ))‖
          ≤ ∫ u : ℝ, ‖(p u : ℂ) * Ψ u - (p u : ℂ) * (G : ℂ)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ u : ℝ, (G * (V_t / 2)) * (u ^ 2 * p u) := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
              (hp_sq.const_mul _) (ae_of_all _ fun u => ?_)
            dsimp only
            rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp0 u)]
            calc p u * ‖Ψ u - (G : ℂ)‖ ≤ p u * (G * (V_t * u ^ 2 / 2)) :=
                  mul_le_mul_of_nonneg_left (hΨ_diff u) (hp0 u)
              _ = (G * (V_t / 2)) * (u ^ 2 * p u) := by ring
        _ = (G * (V_t / 2)) * ∫ u : ℝ, u ^ 2 * p u := integral_const_mul _ _
        _ ≤ (G * (V_t / 2)) * (C_kern / A ^ 2) :=
            mul_le_mul_of_nonneg_left hp_mom (by positivity)
        _ = G * (C_kern * V_t / (2 * A ^ 2)) := by ring
    have hre_diff := (abs_le.mp (le_trans (Complex.abs_re_le_norm _) hdiff_int)).1
    rw [Complex.sub_re, Complex.ofReal_re] at hre_diff
    have heq_Ψ : (∫ u : ℝ, (p u : ℂ) * Ψ u) =
        ∫ u : ℝ, (p u : ℂ) * Complex.exp (Complex.I * (-(R_t * u) : ℝ)) *
          ∏ i : I, (((1 + b i : ℂ) * blaschke (α i) true ((r i : ℂ) * Complex.exp (Complex.I * (w i * u : ℝ))) -
            (1 - b i : ℂ) * blaschke (α i) false ((r i : ℂ) * Complex.exp (Complex.I * (w i * u : ℝ)))) / 2) := by
      congr 1; ext u; dsimp only [Ψ]; ring
    rw [heq_Ψ] at hre_diff
    linarith

/-- Tilted Blaschke lower bound (`eq:lawtilt` in `main.tex`): for any `t ≥ 0`, `A > 0`
satisfying the activity condition `b_i / (1 + s_i) < exp(-t w_i)` and degree `0 ≤ d` with
`d + R_t + A < W`, all four conventions have error at least
`exp(t (R_t - A)) G (1 - C_kern V_t / (2 A²))`. -/
theorem tilted_lower_bound :
    ∃ C_kern : ℝ, 0 < C_kern ∧
    ∀ {I : Type} [Fintype I] {w b : I → ℝ},
      (∀ i, 0 < w i) → (∀ i, 0 ≤ b i) → (∀ i, b i < 1) →
      ∀ {t A d : ℝ}, 0 ≤ t → 0 < A → 0 ≤ d →
      (∀ i, b i / (1 + coordS b i) < Real.exp (-(t * w i))) →
      ∀ (conv : Convention),
      let G_i : I → ℝ := fun i => Real.cosh (t * w i) - coordS b i * Real.sinh (t * w i)
      let q_i : I → ℝ := fun i => (coordS b i * Real.cosh (t * w i) - Real.sinh (t * w i)) / G_i i
      let k_i : I → ℝ := fun i => q_i i / coordS b i
      let G : ℝ := ∏ i, G_i i
      let R_t : ℝ := ∑ i, w i * q_i i
      let V_t : ℝ := ∑ i, w i ^ 2 * (k_i i - q_i i ^ 2)
      d + R_t + A < totalW w →
      Real.exp (t * (R_t - A)) * G * (1 - C_kern * V_t / (2 * A ^ 2)) ≤ approxError conv w b d := by
  obtain ⟨C_kern, hCk_pos, hkern⟩ := exists_bandlimited_kernel
  refine ⟨C_kern, hCk_pos, fun {I} _ w b hw hb0 hb1 {t A d} ht hA hd hact conv => ?_⟩
  intro G_i q_i k_i G R_t V_t hsum
  obtain ⟨p, hp0, hp_int, hp_one, hp_sq, hp_mom, hp_band⟩ := hkern A hA
  obtain ⟨g, hg_bd, hg_deg, hg_corr⟩ :=
    blaschke_filtered_test hw hb0 hb1 ht hA hp0 hp_int hp_one hp_sq hp_mom hp_band hact
  have h1 : unifAvg (fun x => prodDensity b x * walsh Finset.univ x * g x) ≤
      approxError .unconstrained w b d :=
    approxError_ge_of_parity_test hd (by linarith) hg_bd hg_deg
  exact (hg_corr.trans h1).trans (approxError_unconstrained_le hd)

/-- Finite parity-times-filter test at `t = 0` (allowing deterministic signs `b_i = 1`):
produces a bounded test `g` of weighted degree `≤ R + A` with parity correlation at least
`1 - C_kern * (∑ w_i² b_i²) / (2 A²)`. -/
theorem finite_parity_test :
    ∃ C_kern : ℝ, 0 < C_kern ∧
    ∀ {I : Type} [Fintype I] {w b : I → ℝ},
      (∀ i, 0 < w i) → (∀ i, 0 ≤ b i) → (∀ i, b i ≤ 1) →
      ∀ {A : ℝ}, 0 < A →
      ∃ g : Cube I → ℝ,
        (∀ x, |g x| ≤ 1) ∧
        HasWeightedDeg w (totalR w b + A) g ∧
        1 - C_kern * (∑ i : I, w i ^ 2 * b i ^ 2) / (2 * A ^ 2) ≤
          unifAvg (fun x => prodDensity b x * walsh Finset.univ x * g x) := by
  obtain ⟨C_kern, hCk_pos, hkern⟩ := exists_bandlimited_kernel
  refine ⟨C_kern, hCk_pos, fun {I} _ w b hw hb0 hb1 {A} hA => ?_⟩
  classical
  let I₀ : Type := { i : I // b i < 1 }
  let w₀ : I₀ → ℝ := fun i => w i.1
  let b₀ : I₀ → ℝ := fun i => b i.1
  obtain ⟨p, hp0, hp_int, hp_one, hp_sq, hp_mom, hp_band⟩ := hkern A hA
  have hact₀ : ∀ i : I₀, b₀ i / (1 + coordS b₀ i) < Real.exp (-(0 * w₀ i)) := by
    intro i
    simp only [zero_mul, neg_zero, Real.exp_zero]
    have hs_pos : 0 < coordS b₀ i := Real.sqrt_pos.mpr (by nlinarith [hb0 i.1, i.2])
    rw [div_lt_one (by linarith)]
    linarith [i.2]
  obtain ⟨g₀, hg₀_bd, hg₀_deg, hg₀_corr⟩ :=
    blaschke_filtered_test (w := w₀) (b := b₀) (fun i => hw i.1) (fun i => hb0 i.1) (fun i => i.2)
      le_rfl hA hp0 hp_int hp_one hp_sq hp_mom hp_band hact₀
  -- Simplify G, R_0, V_0 at t = 0
  have hR₀ : (∑ i : I₀, w₀ i * ((coordS b₀ i * Real.cosh (0 * w₀ i) - Real.sinh (0 * w₀ i)) /
      (Real.cosh (0 * w₀ i) - coordS b₀ i * Real.sinh (0 * w₀ i)))) = totalR w b := by
    simp only [zero_mul, Real.cosh_zero, Real.sinh_zero, mul_one, mul_zero, sub_zero, div_one]
    unfold totalR
    have hsplit : ∑ i : I, w i * coordS b i =
        ∑ i ∈ Finset.univ.filter (fun i : I => b i < 1), w i * coordS b i := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      have hge : 1 ≤ b i := not_lt.mp (by simpa using hi)
      have heq : b i = 1 := le_antisymm (hb1 i) hge
      simp [coordS, heq]
    rw [hsplit]
    exact Finset.sum_nbij Subtype.val (fun i _ => by simp [i.2])
      (fun _ _ _ _ h => Subtype.ext h)
      (fun i hi => ⟨⟨i, (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  have hG₀ : (∏ i : I₀, (Real.cosh (0 * w₀ i) - coordS b₀ i * Real.sinh (0 * w₀ i))) = 1 := by
    simp
  have hV₀_le : (∑ i : I₀, w₀ i ^ 2 *
      (((coordS b₀ i * Real.cosh (0 * w₀ i) - Real.sinh (0 * w₀ i)) /
        (Real.cosh (0 * w₀ i) - coordS b₀ i * Real.sinh (0 * w₀ i))) / coordS b₀ i -
       ((coordS b₀ i * Real.cosh (0 * w₀ i) - Real.sinh (0 * w₀ i)) /
        (Real.cosh (0 * w₀ i) - coordS b₀ i * Real.sinh (0 * w₀ i))) ^ 2)) ≤
      ∑ i : I, w i ^ 2 * b i ^ 2 := by
    simp only [zero_mul, Real.cosh_zero, Real.sinh_zero, mul_one, mul_zero, sub_zero, div_one]
    have hterm : ∀ i : I₀, w₀ i ^ 2 * (coordS b₀ i / coordS b₀ i - coordS b₀ i ^ 2) =
        w i.1 ^ 2 * b i.1 ^ 2 := by
      intro i
      have hs_pos : 0 < coordS b₀ i := Real.sqrt_pos.mpr (by nlinarith [hb0 i.1, i.2])
      have hs_sq : coordS b₀ i ^ 2 = 1 - b₀ i ^ 2 := Real.sq_sqrt (by nlinarith [hb0 i.1, i.2])
      rw [div_self hs_pos.ne', hs_sq]; ring
    simp_rw [hterm]
    have hsub_eq : ∑ i : I₀, w i.1 ^ 2 * b i.1 ^ 2 =
        ∑ i ∈ Finset.univ.filter (fun i : I => b i < 1), w i ^ 2 * b i ^ 2 :=
      Finset.sum_nbij Subtype.val (fun i _ => by simp [i.2])
        (fun _ _ _ _ h => Subtype.ext h)
        (fun i hi => ⟨⟨i, (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hsub_eq]
    exact Finset.sum_le_univ_sum_of_nonneg fun i => by positivity
  -- Remove unused hG₀ above:
  have _ := hG₀
  -- Lift g₀ to Cube I
  let g : Cube I → ℝ := fun x => g₀ (fun i : I₀ => x i.1)
  refine ⟨g, fun x => hg₀_bd _, ?_, ?_⟩
  · -- Degree bound
    intro J hJ
    by_cases hsub : ∀ i ∈ J, b i < 1
    · let J₀ : Finset I₀ := Finset.univ.filter fun i : I₀ => i.1 ∈ J
      have hJ₀_sum : ∑ i ∈ J₀, w₀ i = ∑ i ∈ J, w i := by
        refine Finset.sum_nbij Subtype.val (fun i hi => by simpa [J₀] using hi)
          (fun _ _ _ _ h => Subtype.ext h) (fun i hi => ⟨⟨i, hsub i hi⟩, by simpa [J₀] using hi, rfl⟩)
          (fun _ _ => rfl)
      have hdeg₀ : walshCoeff g₀ J₀ = 0 := hg₀_deg J₀ (by rw [hJ₀_sum, hR₀]; exact hJ)
      -- Relate walshCoeff g J to walshCoeff g₀ J₀ via product cube equivalence
      let I₁ : Type := { i : I // ¬ b i < 1 }
      let e : Cube I ≃ Cube I₀ × Cube I₁ :=
        { toFun := fun x => (fun i => x i.1, fun i => x i.1)
          invFun := fun p i => if h : b i < 1 then p.1 ⟨i, h⟩ else p.2 ⟨i, h⟩
          left_inv := fun x => by ext i; dsimp; split_ifs <;> rfl
          right_inv := fun p => by
            ext i <;> dsimp
            · exact dite_eq_left i.2
            · exact dite_eq_right i.2 }
      have hwalsh_eq : ∀ x : Cube I, walsh J x = walsh J₀ (e x).1 := by
        intro x; unfold walsh
        symm
        refine Finset.prod_nbij Subtype.val (fun i hi => by simpa [J₀] using hi)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun i hi => ⟨⟨i, hsub i (Finset.mem_coe.mp hi)⟩, by simp [J₀, Finset.mem_coe.mp hi], rfl⟩)
          (fun _ _ => rfl)
      unfold walshCoeff unifAvg at hdeg₀ ⊢
      simp only [smul_eq_mul] at hdeg₀ ⊢
      have hsum : ∑ x : Cube I, g x * walsh J x =
          (Fintype.card (Cube I₁) : ℝ) * ∑ y : Cube I₀, g₀ y * walsh J₀ y := by
        rw [← Equiv.sum_comp e.symm]
        simp_rw [hwalsh_eq]
        rw [Fintype.sum_prod_type]
        have hconst : ∀ y : Cube I₀,
            ∑ z : Cube I₁, g (e.symm (y, z)) * walsh J₀ (e (e.symm (y, z))).1 =
              (Fintype.card (Cube I₁) : ℝ) * (g₀ y * walsh J₀ y) := by
          intro y
          have h1 : ∀ z : Cube I₁, g (e.symm (y, z)) * walsh J₀ (e (e.symm (y, z))).1 =
              g₀ y * walsh J₀ y := by
            intro z; rw [e.apply_symm_apply]; dsimp only [g]
            have harg : (fun i : I₀ => e.symm (y, z) i.1) = y := by
              ext i; exact dite_eq_left i.2
            rw [harg]
          simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp_rw [hconst, ← Finset.mul_sum]
      rw [hsum]
      have h0 : ∑ y : Cube I₀, g₀ y * walsh J₀ y = 0 := by
        convert (mul_eq_zero.mp hdeg₀).resolve_left (inv_ne_zero (card_cube_pos I₀).ne')
      rw [h0, mul_zero, mul_zero]
    · -- Some i₀ ∈ J has ¬ b i₀ < 1; flipping coordinate i₀ negates walsh J x and preserves g x
      have hex : ∃ i₀ ∈ J, ¬ b i₀ < 1 := by
        by_contra h
        exact hsub fun i hi => by by_contra hi'; exact h ⟨i, hi, hi'⟩
      obtain ⟨i₀, hi₀J, hi₀ge⟩ := hex
      let flip : Cube I → Cube I := fun x i => if i = i₀ then !(x i) else x i
      have hflip_inv : Function.Involutive flip := by
        intro x; ext i; dsimp only [flip]; split_ifs <;> simp
      have hg_flip : ∀ x, g (flip x) = g x := by
        intro x; dsimp only [g]; congr 1; ext i
        have hne : i.1 ≠ i₀ := fun h => by subst h; exact hi₀ge i.2
        simp [flip, hne]
      have hw_flip : ∀ x, walsh J (flip x) = -walsh J x := by
        intro x; unfold walsh
        rw [← Finset.mul_prod_erase J _ hi₀J, ← Finset.mul_prod_erase J _ hi₀J]
        have h1 : bit i₀ (flip x) = -bit i₀ x := by
          simp only [bit, flip, ↓reduceIte]; cases x i₀ <;> simp [sgn]
        have h2 : ∏ i ∈ J.erase i₀, bit i (flip x) = ∏ i ∈ J.erase i₀, bit i x :=
          Finset.prod_congr rfl fun i hi => by
            simp [bit, flip, (Finset.mem_erase.mp hi).1]
        rw [h1, h2]; ring
      unfold walshCoeff unifAvg
      have heq : ∑ x : Cube I, g x * walsh J x = -(∑ x : Cube I, g x * walsh J x) := by
        conv_lhs => rw [← Equiv.sum_comp hflip_inv.toPerm]
        simp_rw [Function.Involutive.coe_toPerm, hg_flip, hw_flip, mul_neg, Finset.sum_neg_distrib]
      have hsum0 : ∑ x : Cube I, g x * walsh J x = 0 := by linarith
      rw [hsum0, smul_zero]
  · -- Correlation lower bound: factor unifAvg across I₀ and I₁
    let I₁ : Type := { i : I // ¬ b i < 1 }
    let e : Cube I ≃ Cube I₀ × Cube I₁ :=
      { toFun := fun x => (fun i => x i.1, fun i => x i.1)
        invFun := fun p i => if h : b i < 1 then p.1 ⟨i, h⟩ else p.2 ⟨i, h⟩
        left_inv := fun x => by ext i; dsimp; split_ifs <;> rfl
        right_inv := fun p => by
          ext i <;> dsimp
          · exact dite_eq_left i.2
          · exact dite_eq_right i.2 }
    have hcorr_eq : unifAvg (fun x : Cube I => prodDensity b x * walsh Finset.univ x * g x) =
        unifAvg (fun y : Cube I₀ => prodDensity b₀ y * walsh Finset.univ y * g₀ y) := by
      have hcard : (Fintype.card (Cube I) : ℝ) =
          (Fintype.card (Cube I₀) : ℝ) * (Fintype.card (Cube I₁) : ℝ) := by
        rw [Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul]
      unfold unifAvg
      rw [hcard, mul_inv, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      have hfact : ∀ (y : Cube I₀) (z : Cube I₁),
          prodDensity b (e.symm (y, z)) * walsh Finset.univ (e.symm (y, z)) * g (e.symm (y, z)) =
          (prodDensity b₀ y * walsh Finset.univ y * g₀ y) *
          (∏ i : I₁, (1 + b i.1 * sgn (z i)) * sgn (z i)) := by
        intro y z
        have hg_eq : g (e.symm (y, z)) = g₀ y := by
          dsimp only [g, e]; congr 1; ext i; exact dite_eq_left i.2
        rw [hg_eq]
        have hpd : prodDensity b (e.symm (y, z)) * walsh Finset.univ (e.symm (y, z)) =
            (prodDensity b₀ y * walsh Finset.univ y) *
            (∏ i : I₁, (1 + b i.1 * sgn (z i)) * sgn (z i)) := by
          unfold prodDensity walsh
          rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          have hsplit := Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : I => b i < 1)
            (fun i => (1 + b i * bit i (e.symm (y, z))) * bit i (e.symm (y, z)))
          rw [← hsplit]
          congr 1
          · symm
            refine Finset.prod_nbij Subtype.val (fun i _ => by simp [i.2])
              (fun _ _ _ _ h => Subtype.ext h)
              (fun i hi => ⟨⟨i, (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2⟩, Finset.mem_univ _, rfl⟩)
              (fun i _ => ?_)
            dsimp only [bit, b₀]
            have harg : e.symm (y, z) i.1 = y i := dite_eq_left i.2
            rw [harg]
          · symm
            refine Finset.prod_nbij Subtype.val (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun i hi => ⟨⟨i, (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2⟩, Finset.mem_univ _, rfl⟩)
              (fun i _ => ?_)
            dsimp only [bit]
            have harg : e.symm (y, z) i.1 = z i := dite_eq_right i.2
            rw [harg]
        rw [hpd]; ring
      simp_rw [hfact, ← Finset.mul_sum]
      have hsum_I₁ : ∑ z : Cube I₁, ∏ i : I₁, (1 + b i.1 * sgn (z i)) * sgn (z i) =
          (Fintype.card (Cube I₁) : ℝ) := by
        have havg1 : unifAvg (fun z : Cube I₁ => ∏ i : I₁, (1 + b i.1 * sgn (z i)) * sgn (z i)) = 1 := by
          rw [unifAvg_prod_factor_real (I := I₁) (fun i c => (1 + b i.1 * sgn c) * sgn c)]
          refine Finset.prod_eq_one fun i _ => ?_
          have hbi : b i.1 = 1 := le_antisymm (hb1 i.1) (not_lt.mp i.2)
          simp [sgn, hbi]
        unfold unifAvg at havg1
        simp only [smul_eq_mul] at havg1
        convert ((inv_mul_eq_iff_eq_mul₀ (card_cube_pos I₁).ne').mp havg1).trans (mul_one _)
      simp_rw [hsum_I₁, ← Finset.sum_mul, smul_eq_mul]
      convert (show ((Fintype.card (Cube I₀) : ℝ)⁻¹ * (Fintype.card (Cube I₁) : ℝ)⁻¹) *
          ((∑ x : Cube I₀, prodDensity b₀ x * walsh Finset.univ x * g₀ x) * (Fintype.card (Cube I₁) : ℝ)) =
          (Fintype.card (Cube I₀) : ℝ)⁻¹ * ∑ x : Cube I₀, prodDensity b₀ x * walsh Finset.univ x * g₀ x by
        field_simp [(card_cube_pos I₀).ne', (card_cube_pos I₁).ne'])
    rw [hcorr_eq]
    have hV_mono : C_kern * (∑ i : I₀, w₀ i ^ 2 *
        (((coordS b₀ i * Real.cosh (0 * w₀ i) - Real.sinh (0 * w₀ i)) /
          (Real.cosh (0 * w₀ i) - coordS b₀ i * Real.sinh (0 * w₀ i))) / coordS b₀ i -
         ((coordS b₀ i * Real.cosh (0 * w₀ i) - Real.sinh (0 * w₀ i)) /
          (Real.cosh (0 * w₀ i) - coordS b₀ i * Real.sinh (0 * w₀ i))) ^ 2)) / (2 * A ^ 2) ≤
        C_kern * (∑ i : I, w i ^ 2 * b i ^ 2) / (2 * A ^ 2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hV₀_le hCk_pos.le) (by positivity)
    simp only [zero_mul, Real.exp_zero, Real.cosh_zero, Real.sinh_zero, mul_zero, mul_one,
      sub_zero, div_one, Finset.prod_const_one, one_mul] at hg₀_corr hV_mono
    linarith only [hg₀_corr, hV_mono]

/-! ## Section 5: Moderate deviations -/

/-- Calculus helper for the tilted lower bound: for `0 ≤ b < 1`, `h > 0`, `t ≥ 0` with
`t * h ≤ s / 4`, we have `b / (1 + s) < exp(-t h)`, and on `[0, t]`:
- `G(u) = cosh(u h) - s sinh(u h)` satisfies `exp(-u h) ≤ G(u) ≤ 1`,
- `q(u) = (s cosh(u h) - sinh(u h)) / G(u)` satisfies `q'(u) = -h (1 - q(u)²) = -h b² / G(u)²`,
- `(log G(u) + u h q(u))' = -u h² (1 - q(u)²)`. -/
private lemma tilted_coord_calculus {b h t : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) (hh : 0 < h)
    (ht : 0 ≤ t) (hth : t * h ≤ Real.sqrt (1 - b ^ 2) / 4) :
    let s := Real.sqrt (1 - b ^ 2)
    let G : ℝ → ℝ := fun u => Real.cosh (u * h) - s * Real.sinh (u * h)
    let q : ℝ → ℝ := fun u => (s * Real.cosh (u * h) - Real.sinh (u * h)) / G u
    b / (1 + s) < Real.exp (-(t * h)) ∧
    (∀ u ∈ Set.Icc 0 t, Real.exp (-(u * h)) ≤ G u ∧ G u ≤ 1 ∧ 0 < G u ∧
      1 - (q u) ^ 2 = b ^ 2 / (G u) ^ 2 ∧
      b ^ 2 ≤ 1 - (q u) ^ 2 ∧ 1 - (q u) ^ 2 ≤ b ^ 2 * Real.exp (2 * t * h)) ∧
    h ^ 2 * b ^ 2 * t ≤ h * s - h * q t ∧
    -(h ^ 2 * b ^ 2 * Real.exp (2 * t * h) * t ^ 2 / 2) ≤ Real.log (G t) + t * (h * q t) := by
  intro s G q
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have hs_le : s ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
  have hs_sq : s ^ 2 = 1 - b ^ 2 := Real.sq_sqrt (by nlinarith)
  have hact : b / (1 + s) < Real.exp (-(t * h)) := by
    rw [div_lt_iff₀ (by linarith)]
    have h1 : 1 - t * h ≤ Real.exp (-(t * h)) := by linarith [Real.add_one_le_exp (-(t * h))]
    have h2 : 1 - s / 4 ≤ 1 - t * h := by linarith
    have h3 : b < (1 - s / 4) * (1 + s) := by nlinarith
    exact lt_of_lt_of_le h3 (mul_le_mul_of_nonneg_right (h2.trans h1) (by linarith))
  have hpt : ∀ u ∈ Set.Icc 0 t, Real.exp (-(u * h)) ≤ G u ∧ G u ≤ 1 ∧ 0 < G u ∧
      1 - (q u) ^ 2 = b ^ 2 / (G u) ^ 2 ∧
      b ^ 2 ≤ 1 - (q u) ^ 2 ∧ 1 - (q u) ^ 2 ≤ b ^ 2 * Real.exp (2 * t * h) := by
    intro u hu
    have hu0 : 0 ≤ u := hu.1
    have hut : u ≤ t := hu.2
    have huh0 : 0 ≤ u * h := mul_nonneg hu0 hh.le
    have hG_ge : Real.exp (-(u * h)) ≤ G u := by
      dsimp only [G]
      rw [Real.cosh_eq, Real.sinh_eq]
      have he : Real.exp (-(u * h)) ≤ Real.exp (u * h) := Real.exp_le_exp.mpr (by linarith)
      nlinarith
    have hG_pos : 0 < G u := lt_of_lt_of_le (Real.exp_pos _) hG_ge
    have hG_le : G u ≤ 1 := by
      dsimp only [G]
      have h1 : Real.cosh (u * h) - s * Real.sinh (u * h) ≤ 1 ↔
          Real.cosh (u * h) - 1 ≤ s * Real.sinh (u * h) := by constructor <;> intro h <;> linarith
      rw [h1, Real.cosh_eq, Real.sinh_eq]
      -- cosh x - 1 = (e^x + e^{-x} - 2)/2 = (e^{x/2} - e^{-x/2})^2 / 2
      -- Compare (e^x + e^{-x} - 2) ≤ s (e^x - e^{-x})
      -- Equivalently (e^x - 1)(1 - e^{-x}) ≤ s (e^x - e^{-x})
      -- Since e^x - e^{-x} = (e^x - 1) + (1 - e^{-x}) ≥ 0 and 1 - e^{-x} ≤ x ≤ s/4 ≤ s:
      have hx_le_s : u * h ≤ s := by nlinarith
      have he1 : 1 ≤ Real.exp (u * h) := Real.one_le_exp huh0
      have he2 : 1 - u * h ≤ Real.exp (-(u * h)) := by linarith [Real.add_one_le_exp (-(u * h))]
      have hdiff : (Real.exp (u * h) + Real.exp (-(u * h))) / 2 - 1 =
          (Real.exp (u * h) - 1) * (1 - Real.exp (-(u * h))) / 2 := by
        have hmul : Real.exp (u * h) * Real.exp (-(u * h)) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        nlinarith
      rw [hdiff]
      have h1me : 1 - Real.exp (-(u * h)) ≤ s := by linarith
      have hge0 : 0 ≤ Real.exp (u * h) - 1 := by linarith
      have hle2 : Real.exp (u * h) - 1 ≤ Real.exp (u * h) - Real.exp (-(u * h)) := by
        linarith [Real.exp_le_one_iff.mpr (by linarith : -(u * h) ≤ 0)]
      calc (Real.exp (u * h) - 1) * (1 - Real.exp (-(u * h))) / 2
          ≤ (Real.exp (u * h) - 1) * s / 2 := by
            nlinarith
        _ ≤ (Real.exp (u * h) - Real.exp (-(u * h))) * s / 2 := by nlinarith
        _ = s * ((Real.exp (u * h) - Real.exp (-(u * h))) / 2) := by ring
    have h1q : 1 - (q u) ^ 2 = b ^ 2 / (G u) ^ 2 := by
      dsimp only [q]
      rw [div_pow, one_sub_div (pow_ne_zero 2 hG_pos.ne')]
      congr 1
      dsimp only [G]
      have hcs : Real.cosh (u * h) ^ 2 - Real.sinh (u * h) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
      nlinarith [hs_sq]
    have h1q_ge : b ^ 2 ≤ 1 - (q u) ^ 2 := by
      rw [h1q, le_div_iff₀ (pow_pos hG_pos 2)]
      have hG2 : (G u) ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg b]
    have h1q_le : 1 - (q u) ^ 2 ≤ b ^ 2 * Real.exp (2 * t * h) := by
      rw [h1q, div_le_iff₀ (pow_pos hG_pos 2)]
      have hG2 : Real.exp (-(2 * u * h)) ≤ (G u) ^ 2 := by
        have : Real.exp (-(2 * u * h)) = (Real.exp (-(u * h))) ^ 2 := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        rw [this]; exact pow_le_pow_left₀ (Real.exp_pos _).le hG_ge 2
      have hmul1 : 1 ≤ Real.exp (2 * t * h) * (G u) ^ 2 := by
        calc (1 : ℝ) = Real.exp (2 * u * h) * Real.exp (-(2 * u * h)) := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          _ ≤ Real.exp (2 * t * h) * (G u) ^ 2 :=
              mul_le_mul (Real.exp_le_exp.mpr (by nlinarith)) hG2 (Real.exp_pos _).le (Real.exp_pos _).le
      nlinarith [sq_nonneg b]
    exact ⟨hG_ge, hG_le, hG_pos, h1q, h1q_ge, h1q_le⟩
  -- Derivatives of G, q, and log G + u h q on [0, t]
  have hcosh_d : ∀ x : ℝ, HasDerivAt Real.cosh (Real.sinh x) x := by
    intro x
    have heq : Real.cosh = fun y => (Real.exp y + Real.exp (-y)) / 2 := funext Real.cosh_eq
    rw [heq, Real.sinh_eq]
    have h1 : HasDerivAt (fun y : ℝ => (Real.exp y + Real.exp (-y)) / 2)
        ((Real.exp x + Real.exp (-x) * -1) / 2) x :=
      ((Real.hasDerivAt_exp x).add ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x))).div_const 2
    convert h1 using 1; ring
  have hsinh_d : ∀ x : ℝ, HasDerivAt Real.sinh (Real.cosh x) x := by
    intro x
    have heq : Real.sinh = fun y => (Real.exp y - Real.exp (-y)) / 2 := funext Real.sinh_eq
    rw [heq, Real.cosh_eq]
    have h1 : HasDerivAt (fun y : ℝ => (Real.exp y - Real.exp (-y)) / 2)
        ((Real.exp x - Real.exp (-x) * -1) / 2) x :=
      ((Real.hasDerivAt_exp x).sub ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x))).div_const 2
    convert h1 using 1; ring
  have hG_deriv : ∀ u : ℝ, HasDerivAt G (-h * (s * Real.cosh (u * h) - Real.sinh (u * h))) u := by
    intro u
    have huh : HasDerivAt (fun x : ℝ => x * h) h u := by simpa using (hasDerivAt_id u).mul_const h
    have hc : HasDerivAt (fun x : ℝ => Real.cosh (x * h)) (Real.sinh (u * h) * h) u := by
      simpa [Function.comp_def] using (hcosh_d (u * h)).comp u huh
    have hs' : HasDerivAt (fun x : ℝ => s * Real.sinh (x * h)) (s * (Real.cosh (u * h) * h)) u := by
      simpa [Function.comp_def] using ((hsinh_d (u * h)).comp u huh).const_mul s
    convert hc.sub hs' using 1; ring
  have hq_deriv : ∀ u ∈ Set.Icc 0 t, HasDerivAt q (-h * (1 - (q u) ^ 2)) u := by
    intro u hu
    have hG_pos := (hpt u hu).2.2.1
    have huh : HasDerivAt (fun x : ℝ => x * h) h u := by simpa using (hasDerivAt_id u).mul_const h
    have hnum : HasDerivAt (fun x : ℝ => s * Real.cosh (x * h) - Real.sinh (x * h))
        (-h * G u) u := by
      have hc : HasDerivAt (fun x : ℝ => s * Real.cosh (x * h)) (s * (Real.sinh (u * h) * h)) u := by
        simpa [Function.comp_def] using ((hcosh_d (u * h)).comp u huh).const_mul s
      have hs' : HasDerivAt (fun x : ℝ => Real.sinh (x * h)) (Real.cosh (u * h) * h) u := by
        simpa [Function.comp_def] using (hsinh_d (u * h)).comp u huh
      convert hc.sub hs' using 1; dsimp only [G]; ring
    have hdiv := hnum.div (hG_deriv u) hG_pos.ne'
    convert hdiv using 1
    dsimp only [q]
    field_simp [hG_pos.ne']; ring
  have hf_deriv : ∀ u ∈ Set.Icc 0 t,
      HasDerivAt (fun x : ℝ => Real.log (G x) + x * (h * q x))
        (-(u * h ^ 2 * (1 - (q u) ^ 2))) u := by
    intro u hu
    have hG_pos := (hpt u hu).2.2.1
    have hlog := (hG_deriv u).log hG_pos.ne'
    have hmul : HasDerivAt (fun x : ℝ => x * (h * q x))
        (1 * (h * q u) + u * (h * (-h * (1 - (q u) ^ 2)))) u :=
      (hasDerivAt_id u).mul ((hq_deriv u hu).const_mul h)
    have hsum := hlog.add hmul
    convert hsum using 1
    have hqG : q u * G u = s * Real.cosh (u * h) - Real.sinh (u * h) := div_mul_cancel₀ _ hG_pos.ne'
    field_simp [hG_pos.ne']
    nlinarith only [hqG]
  -- FTC for h s - h q(t) = ∫_0^t h² (1 - q(u)²) du ≥ h b² t? Wait: q'(u) = -h (1 - q²), so s - q(t) = ∫ h (1 - q²) du
  have hq_cont : ContinuousOn (fun u => -h * (1 - (q u) ^ 2)) (Set.uIcc 0 t) := by
    rw [Set.uIcc_of_le ht]
    refine ContinuousOn.mul continuousOn_const (ContinuousOn.sub continuousOn_const ?_)
    refine ContinuousOn.pow ?_ 2
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu => (hpt u hu).2.2.1.ne'
  have hq_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun u hu => hq_deriv u (by rwa [Set.uIcc_of_le ht] at hu))
    (ContinuousOn.intervalIntegrable hq_cont)
  have hq0 : q 0 = s := by simp [q, G]
  rw [hq0] at hq_ftc
  have hΔ_ge : h ^ 2 * b ^ 2 * t ≤ h * s - h * q t := by
    have h1 : h * b ^ 2 * t ≤ s - q t := by
      have hneg : s - q t = ∫ u in (0 : ℝ)..t, h * (1 - (q u) ^ 2) := by
        have := congrArg Neg.neg hq_ftc
        rw [← intervalIntegral.integral_neg] at this
        simpa [neg_mul] using this.symm
      rw [hneg]
      have hle := intervalIntegral.integral_mono_on (μ := volume) ht
        (ContinuousOn.intervalIntegrable continuousOn_const)
        (ContinuousOn.intervalIntegrable (by
          rw [Set.uIcc_of_le ht]
          exact ContinuousOn.mul continuousOn_const
            (ContinuousOn.sub continuousOn_const (ContinuousOn.pow
              (ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu => (hpt u hu).2.2.1.ne') 2))))
        (fun u hu => mul_le_mul_of_nonneg_left (hpt u hu).2.2.2.2.1 hh.le)
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using hle
    have hmul : h ^ 2 * b ^ 2 * t = h * (h * b ^ 2 * t) := by ring
    rw [hmul, ← mul_sub]
    exact mul_le_mul_of_nonneg_left h1 hh.le
  have hf_cont : ContinuousOn (fun u => -(u * h ^ 2 * (1 - (q u) ^ 2))) (Set.uIcc 0 t) := by
    rw [Set.uIcc_of_le ht]
    refine ContinuousOn.neg (ContinuousOn.mul (ContinuousOn.mul continuousOn_id continuousOn_const) ?_)
    exact ContinuousOn.sub continuousOn_const (ContinuousOn.pow
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu => (hpt u hu).2.2.1.ne') 2)
  have hf_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun u hu => hf_deriv u (by rwa [Set.uIcc_of_le ht] at hu))
    (ContinuousOn.intervalIntegrable hf_cont)
  have hG0 : G 0 = 1 := by simp [G]
  simp only [hG0, Real.log_one, zero_mul, add_zero, sub_zero] at hf_ftc
  have hf_ge : -(h ^ 2 * b ^ 2 * Real.exp (2 * t * h) * t ^ 2 / 2) ≤
      Real.log (G t) + t * (h * q t) := by
    rw [← hf_ftc]
    have hle := intervalIntegral.integral_mono_on (μ := volume)
      (f := fun u : ℝ => -(u * h ^ 2 * (b ^ 2 * Real.exp (2 * t * h))))
      (g := fun u : ℝ => -(u * h ^ 2 * (1 - (q u) ^ 2))) ht
      (ContinuousOn.intervalIntegrable (by fun_prop))
      (ContinuousOn.intervalIntegrable hf_cont)
      (fun u hu => by
        have h1 := (hpt u hu).2.2.2.2.2
        have h2 : u * h ^ 2 * (1 - (q u) ^ 2) ≤ u * h ^ 2 * (b ^ 2 * Real.exp (2 * t * h)) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg hu.1 (sq_nonneg h))
        linarith)
    have hval : ∫ u in (0 : ℝ)..t, -(u * h ^ 2 * (b ^ 2 * Real.exp (2 * t * h))) =
        -(h ^ 2 * b ^ 2 * Real.exp (2 * t * h) * t ^ 2 / 2) := by
      have : (fun u : ℝ => -(u * h ^ 2 * (b ^ 2 * Real.exp (2 * t * h)))) =
          fun u => (-(h ^ 2 * b ^ 2 * Real.exp (2 * t * h))) * u := by ext u; ring
      rw [this, intervalIntegral.integral_const_mul, integral_id]; ring
    rwa [hval] at hle
  exact ⟨hact, hpt, hΔ_ge, hf_ge⟩

set_option maxHeartbeats 400000 in
/-- **Moderate deviations** (`main.tex`, Section `sec:law`, "Converse and moderate deviations"):
if `x_n → ∞` and `x_n * H_n → 0` where `h_{n,i} ≤ H_n * s_{n,i}` (i.e. `x_n * max_i (h_{n,i} / s_{n,i}) → 0`),
then under all four conventions, `log E(S_n + x_n T_n) / x_n² → -1 / 2`. -/
theorem moderate_deviations
    {I : ℕ → Type} [∀ n, Fintype (I n)]
    (w b : ∀ n, I n → ℝ)
    (hw : ∀ n i, 0 < w n i)
    (_hb : ∀ n i, |b n i| ≤ 1)
    (hT : ∀ n, 0 < totalT (w n) (b n))
    (H x : ℕ → ℝ)
    (hH0 : ∀ n, 0 ≤ H n)
    (hH : ∀ n i, normWeight (w n) (b n) i ≤ H n * coordS (b n) i)
    (hx : Tendsto x atTop atTop)
    (hxH : Tendsto (fun n => x n * H n) atTop (nhds 0))
    (conv : Convention) :
    Tendsto (fun n =>
      Real.log (approxError conv (w n) (b n) (totalS (w n) (b n) + x n * totalT (w n) (b n))) /
        (x n) ^ 2)
      atTop (nhds (-1 / 2)) := by
  -- Helper: for each n, normalized weights h_n = normWeight (w n) (b n) and reflected biases |b n|
  have hnorm_b_lt : ∀ n i, |b n i| < 1 := by
    intro n i
    have hnw : 0 < normWeight (w n) (b n) i := div_pos (hw n i) (hT n)
    have hle := hH n i
    have hs_pos : 0 < coordS (b n) i := by
      by_contra hle0
      have hs0 : coordS (b n) i = 0 := le_antisymm (not_lt.mp hle0) (Real.sqrt_nonneg _)
      rw [hs0, mul_zero] at hle; linarith
    have h1 : 0 < 1 - (b n i) ^ 2 := by
      by_contra h; exact absurd (Real.sqrt_eq_zero_of_nonpos (not_lt.mp h)) hs_pos.ne'
    have hsq : |b n i| ^ 2 < 1 := by rw [sq_abs]; linarith
    nlinarith [abs_nonneg (b n i)]
  have hscale_eq : ∀ n,
      approxError conv (w n) (b n) (totalS (w n) (b n) + x n * totalT (w n) (b n)) =
      approxError conv (normWeight (w n) (b n)) (fun i => |b n i|)
        (totalS (normWeight (w n) (b n)) (fun i => |b n i|) + x n) := by
    intro n
    have hTpos := hT n
    have h1 := approxError_scale conv (w := w n) (b := b n)
      (d := totalS (w n) (b n) + x n * totalT (w n) (b n)) (c := (totalT (w n) (b n))⁻¹)
      (inv_pos.mpr hTpos)
    have hw_eq : (fun i => (totalT (w n) (b n))⁻¹ * w n i) = normWeight (w n) (b n) := by
      ext i; unfold normWeight; ring
    have hs_eq : ∀ i, coordS (fun j => |b n j|) i = coordS (b n) i := fun i => by
      unfold coordS; simp [sq_abs]
    have hd_eq : (totalT (w n) (b n))⁻¹ * (totalS (w n) (b n) + x n * totalT (w n) (b n)) =
        totalS (normWeight (w n) (b n)) (fun i => |b n i|) + x n := by
      unfold totalS totalW totalR normWeight
      simp_rw [hs_eq]
      rw [mul_add, mul_sub, Finset.mul_sum, Finset.mul_sum]
      have h1' : (totalT (w n) (b n))⁻¹ * (x n * totalT (w n) (b n)) = x n := by
        field_simp [hTpos.ne']
      rw [h1']; congr 1; congr 1
      · refine Finset.sum_congr rfl fun i _ => by ring
      · refine Finset.sum_congr rfl fun i _ => by ring
    rw [← h1, hw_eq, hd_eq, approxError_abs_bias]
  -- Prove convergence via Metric.tendsto_atTop (ε-N), shrinking ε to min ε 1
  rw [Metric.tendsto_atTop]
  intro ε_raw hε_raw
  let ε : ℝ := min ε_raw 1
  have hε : 0 < ε := lt_min hε_raw zero_lt_one
  have hε1 : ε ≤ 1 := min_le_right _ _
  suffices ∃ N, ∀ n ≥ N,
      dist (Real.log (approxError conv (w n) (b n) (totalS (w n) (b n) + x n * totalT (w n) (b n))) /
        (x n) ^ 2) (-1 / 2) < ε by
    obtain ⟨N, hN⟩ := this
    exact ⟨N, fun n hn => lt_of_lt_of_le (hN n hn) (min_le_left _ _)⟩
  -- Step 1: Lower bound using tilted_lower_bound
  obtain ⟨C_kern, hCk_pos, htilt⟩ := tilted_lower_bound
  let A : ℝ := Real.sqrt (2 * C_kern) + 1
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  have hA_sq : 2 * C_kern < A ^ 2 := by
    have h1 : Real.sqrt (2 * C_kern) < A := by dsimp only [A]; linarith
    have h2 : (Real.sqrt (2 * C_kern)) ^ 2 = 2 * C_kern := Real.sq_sqrt (by positivity)
    nlinarith [Real.sqrt_nonneg (2 * C_kern)]
  -- Step 2: Upper bound using smoothing_estimate
  let η : ℝ := min (1 / 16) (ε / 10)
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η < 1 / 8 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  obtain ⟨c_sm, C_sm, hc_sm, hC_sm, hsmooth⟩ := smoothing_estimate hη0 hη1
  -- Extract N where all asymptotic conditions hold simultaneously
  have hH_zero : Tendsto H atTop (nhds 0) := by
    have h1 : Tendsto (fun n => (x n * H n) * (x n)⁻¹) atTop (nhds (0 * 0)) :=
      hxH.mul (tendsto_inv_atTop_zero.comp hx)
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hx.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with n hn
    have hxn : x n ≠ 0 := by linarith
    field_simp [hxn]
  have htH_zero : Tendsto (fun n => (x n + A + 1) * H n) atTop (nhds 0) := by
    have : (fun n => (x n + A + 1) * H n) = fun n => x n * H n + (A + 1) * H n := by
      ext n; ring
    rw [this]
    simpa using hxH.add (hH_zero.const_mul (A + 1))
  have hδ_pos : 0 < min (1 / 4) (Real.log (1 + ε / 4) / 2) :=
    lt_min (by norm_num) (div_pos (Real.log_pos (by linarith)) (by norm_num))
  have hev_x : ∀ᶠ n in atTop, 2 ≤ x n := hx.eventually (Filter.eventually_ge_atTop 2)
  have hev_x_inv : ∀ᶠ n in atTop,
      (A + 1) / x n ≤ min (ε / 16) (1 / 4) ∧
      (A * (x n + A + 1) + Real.log 2) / (x n) ^ 2 ≤ ε / 4 ∧
      Real.log C_sm / (x n) ^ 2 ≤ η := by
    have h1 : Tendsto (fun n => (A + 1) / x n) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hx).const_mul (A + 1)
    have h2 : Tendsto (fun n => (A * (x n + A + 1) + Real.log 2) / (x n) ^ 2) atTop (nhds 0) := by
      have heq : ∀ᶠ n in atTop, (A * (x n + A + 1) + Real.log 2) / (x n) ^ 2 =
          A * (x n)⁻¹ + (A * (A + 1) + Real.log 2) * ((x n)⁻¹) ^ 2 := by
        filter_upwards [hx.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with n hn
        have hxn : x n ≠ 0 := by linarith
        field_simp [hxn]; ring
      refine Filter.Tendsto.congr' (EventuallyEq.symm heq) ?_
      have hinv := tendsto_inv_atTop_zero.comp hx
      simpa using (hinv.const_mul A).add ((hinv.pow 2).const_mul (A * (A + 1) + Real.log 2))
    have h3 : Tendsto (fun n => Real.log C_sm / (x n) ^ 2) atTop (nhds 0) := by
      have hinv2 := (tendsto_inv_atTop_zero.comp hx).pow 2
      have := hinv2.const_mul (Real.log C_sm)
      simpa [div_eq_mul_inv, inv_pow] using this
    exact (h1.eventually (Iic_mem_nhds (lt_min (by positivity) (by norm_num)))).and
      ((h2.eventually (Iic_mem_nhds (by positivity))).and
       (h3.eventually (Iic_mem_nhds hη0)))
  have hev_tH : ∀ᶠ n in atTop, (x n + A + 1) * H n ≤ min (1 / 4) (Real.log (1 + ε / 4) / 2) :=
    htH_zero.eventually (Iic_mem_nhds hδ_pos)
  have hev_sm : ∀ᶠ n in atTop, x n * H n ≤ c_sm * (1 - η) :=
    hxH.eventually (Iic_mem_nhds (mul_pos hc_sm (by linarith)))
  have hev_all := hev_x.and (hev_x_inv.and (hev_tH.and hev_sm))
  rw [Filter.eventually_atTop] at hev_all
  obtain ⟨N, hN⟩ := hev_all
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hx2, ⟨hx_rat, hx_lin, hx_Csm⟩, htH_le, hxH_sm⟩ := hN n hn
  have hx_pos : 0 < x n := by linarith
  have hx2_pos : 0 < (x n) ^ 2 := sq_pos_of_pos hx_pos
  rw [Real.dist_eq, hscale_eq n]
  set h_w := normWeight (w n) (b n)
  set b_a := fun i : I n => |b n i|
  set E := approxError conv h_w b_a (totalS h_w b_a + x n)
  have hhw : ∀ i, 0 < h_w i := fun i => div_pos (hw n i) (hT n)
  have hb0 : ∀ i, 0 ≤ b_a i := fun i => abs_nonneg _
  have hb1 : ∀ i, b_a i < 1 := fun i => hnorm_b_lt n i
  have hs_eq : ∀ i, coordS b_a i = coordS (b n) i := fun i => by unfold coordS; simp [b_a, sq_abs]
  have hV_eq : ∑ i : I n, (h_w i) ^ 2 * (b_a i) ^ 2 = 1 := by
    have hTpos := hT n
    have hTsq : (totalT (w n) (b n)) ^ 2 = ∑ i : I n, (w n i) ^ 2 * (b n i) ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun i _ => by positivity)
    dsimp only [h_w, b_a, normWeight]
    simp_rw [div_pow, sq_abs, div_mul_eq_mul_div, ← Finset.sum_div, ← hTsq]
    exact div_self (pow_ne_zero 2 hTpos.ne')
  -- Lower bound on E
  set t := x n + A + 1
  have ht_pos : 0 < t := by dsimp only [t]; linarith
  have hth_i : ∀ i : I n, t * h_w i ≤ coordS b_a i / 4 := by
    intro i
    have h1 : t * H n ≤ 1 / 4 := htH_le.trans (min_le_left _ _)
    have h2 : h_w i ≤ H n * coordS b_a i := by rw [hs_eq]; exact hH n i
    calc t * h_w i ≤ t * (H n * coordS b_a i) := mul_le_mul_of_nonneg_left h2 ht_pos.le
      _ = (t * H n) * coordS b_a i := by ring
      _ ≤ (1 / 4) * coordS b_a i := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
      _ = coordS b_a i / 4 := by ring
  have hcalc := fun i : I n => tilted_coord_calculus (hb0 i) (hb1 i) (hhw i) ht_pos.le (hth_i i)
  let G_i : I n → ℝ := fun i => Real.cosh (t * h_w i) - coordS b_a i * Real.sinh (t * h_w i)
  let q_i : I n → ℝ := fun i => (coordS b_a i * Real.cosh (t * h_w i) - Real.sinh (t * h_w i)) / G_i i
  let k_i : I n → ℝ := fun i => q_i i / coordS b_a i
  let G : ℝ := ∏ i, G_i i
  let R_t : ℝ := ∑ i, h_w i * q_i i
  let V_t : ℝ := ∑ i, h_w i ^ 2 * (k_i i - q_i i ^ 2)
  have hG_i_pos : ∀ i, 0 < G_i i := fun i => ((hcalc i).2.1 t ⟨ht_pos.le, le_rfl⟩).2.2.1
  have hG_pos : 0 < G := Finset.prod_pos fun i _ => hG_i_pos i
  -- Wait: tilted_coord_calculus had `h * b^2 * t` instead of `h^2 * b^2 * t` — let's use the exact
  -- integral bound on s - q(t) directly, or fix tilted_coord_calculus! (We'll fix it right above!)
  have hΔ_ge : t ≤ totalR h_w b_a - R_t := by
    unfold totalR
    rw [← Finset.sum_sub_distrib]
    calc t = ∑ i : I n, (h_w i) ^ 2 * (b_a i) ^ 2 * t := by rw [← Finset.sum_mul, hV_eq, one_mul]
      _ ≤ ∑ i : I n, (h_w i * coordS b_a i - h_w i * q_i i) :=
          Finset.sum_le_sum fun i _ => (hcalc i).2.2.1
  have hsum_deg : (totalS h_w b_a + x n) + R_t + A < totalW h_w := by
    unfold totalS; dsimp only [t] at hΔ_ge; linarith
  have hS_nonneg : 0 ≤ totalS h_w b_a := by
    unfold totalS totalW totalR
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun i _ => ?_
    have hs1 : coordS b_a i ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [hb0 i])
    nlinarith [hhw i]
  have hd_nonneg : 0 ≤ totalS h_w b_a + x n := by linarith
  have htilt_n := htilt hhw hb0 hb1 ht_pos.le hA_pos hd_nonneg (fun i => (hcalc i).1) conv hsum_deg
  have hexp_2tH : Real.exp (2 * t * H n) ≤ 1 + ε / 4 := by
    have h1 : 2 * t * H n ≤ Real.log (1 + ε / 4) := by
      have := htH_le.trans (min_le_right _ _)
      dsimp only [t]; linarith
    calc Real.exp (2 * t * H n) ≤ Real.exp (Real.log (1 + ε / 4)) := Real.exp_le_exp.mpr h1
      _ = 1 + ε / 4 := Real.exp_log (by linarith)
  have hexp_2tH_le2 : Real.exp (2 * t * H n) ≤ 2 := by
    have h1 : 2 * t * H n ≤ 1 / 2 := by
      have := htH_le.trans (min_le_left _ _); dsimp only [t]; linarith
    have h2 : Real.exp (1 / 2) ≤ 2 := by
      have hneg : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2)) := by
        linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      rw [Real.exp_neg] at hneg
      have := mul_le_mul_of_nonneg_right hneg (Real.exp_pos (1 / 2)).le
      rw [inv_mul_cancel₀ (Real.exp_pos (1 / 2)).ne'] at this
      linarith
    exact (Real.exp_le_exp.mpr h1).trans h2
  have hVt_le : V_t ≤ 2 := by
    have h1 : V_t ≤ Real.exp (2 * t * H n) := by
      calc V_t = ∑ i : I n, (h_w i) ^ 2 * (k_i i - (q_i i) ^ 2) := rfl
        _ ≤ ∑ i : I n, (h_w i) ^ 2 * (1 - (q_i i) ^ 2) := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            have hbt := blaschke_tilted_parity_bound (hb0 i) (hb1 i) (mul_nonneg ht_pos.le (hhw i).le)
              ((hcalc i).1) 0
            have hs_pos : 0 < coordS b_a i := Real.sqrt_pos.mpr (by nlinarith [hb0 i, hb1 i])
            have hk1 : k_i i ≤ 1 := (div_le_one hs_pos).mpr hbt.2.2.1
            linarith
        _ ≤ ∑ i : I n, (h_w i) ^ 2 * ((b_a i) ^ 2 * Real.exp (2 * t * H n)) := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            have h1q := ((hcalc i).2.1 t ⟨ht_pos.le, le_rfl⟩).2.2.2.2.2
            have hhi : h_w i ≤ H n := by
              have hs1 : coordS (b n) i ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [hnorm_b_lt n i])
              calc h_w i ≤ H n * coordS (b n) i := hH n i
                _ ≤ H n * 1 := mul_le_mul_of_nonneg_left hs1 (hH0 n)
                _ = H n := mul_one _
            exact h1q.trans (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (by nlinarith)) (sq_nonneg _))
        _ = Real.exp (2 * t * H n) := by
            have hsum_eq : ∑ i : I n, (h_w i) ^ 2 * ((b_a i) ^ 2 * Real.exp (2 * t * H n)) =
                (∑ i : I n, (h_w i) ^ 2 * (b_a i) ^ 2) * Real.exp (2 * t * H n) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
            rw [hsum_eq, hV_eq, one_mul]
    exact h1.trans hexp_2tH_le2
  have hfactor_ge : (1 : ℝ) / 2 ≤ 1 - C_kern * V_t / (2 * A ^ 2) := by
    have h1 : C_kern * V_t / (2 * A ^ 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hCk_pos, hVt_le, hA_sq]
    linarith only [h1]
  have hlogG_ge : -(Real.exp (2 * t * H n) * t ^ 2 / 2) ≤ Real.log G + t * R_t := by
    have hlog_prod : Real.log G = ∑ i : I n, Real.log (G_i i) :=
      Real.log_prod fun i _ => (hG_i_pos i).ne'
    rw [hlog_prod]; dsimp only [R_t]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    calc -(Real.exp (2 * t * H n) * t ^ 2 / 2)
        = ∑ i : I n, -((h_w i) ^ 2 * (b_a i) ^ 2 * Real.exp (2 * t * H n) * t ^ 2 / 2) := by
          rw [Finset.sum_neg_distrib]
          have : ∑ i : I n, (h_w i) ^ 2 * (b_a i) ^ 2 * Real.exp (2 * t * H n) * t ^ 2 / 2 =
              (∑ i : I n, (h_w i) ^ 2 * (b_a i) ^ 2) * (Real.exp (2 * t * H n) * t ^ 2 / 2) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
          rw [this, hV_eq, one_mul]
      _ ≤ ∑ i : I n, (Real.log (G_i i) + t * (h_w i * q_i i)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hhi : h_w i ≤ H n := by
            have hs1 : coordS (b n) i ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [hnorm_b_lt n i])
            calc h_w i ≤ H n * coordS (b n) i := hH n i
              _ ≤ H n * 1 := mul_le_mul_of_nonneg_left hs1 (hH0 n)
              _ = H n := mul_one _
          have h1 : -((h_w i) ^ 2 * (b_a i) ^ 2 * Real.exp (2 * t * h_w i) * t ^ 2 / 2) ≤
              Real.log (G_i i) + t * (h_w i * q_i i) := (hcalc i).2.2.2
          have h2 : (h_w i) ^ 2 * (b_a i) ^ 2 * Real.exp (2 * t * h_w i) * t ^ 2 / 2 ≤
              (h_w i) ^ 2 * (b_a i) ^ 2 * Real.exp (2 * t * H n) * t ^ 2 / 2 := by
            have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hhi (by positivity) : 2 * t * h_w i ≤ 2 * t * H n)
            have hnn : 0 ≤ (h_w i) ^ 2 * (b_a i) ^ 2 * t ^ 2 / 2 := by positivity
            have := mul_le_mul_of_nonneg_left he hnn
            linarith only [this, show (h_w i) ^ 2 * (b_a i) ^ 2 * t ^ 2 / 2 * Real.exp (2 * t * h_w i) =
              (h_w i) ^ 2 * (b_a i) ^ 2 * Real.exp (2 * t * h_w i) * t ^ 2 / 2 by ring,
              show (h_w i) ^ 2 * (b_a i) ^ 2 * t ^ 2 / 2 * Real.exp (2 * t * H n) =
              (h_w i) ^ 2 * (b_a i) ^ 2 * Real.exp (2 * t * H n) * t ^ 2 / 2 by ring]
          linarith only [h1, h2]
  have hE_lower : Real.exp (-(Real.exp (2 * t * H n) * t ^ 2 / 2) - A * t) / 2 ≤ E := by
    have h1 : Real.exp (-(Real.exp (2 * t * H n) * t ^ 2 / 2) - A * t) ≤
        Real.exp (t * (R_t - A)) * G := by
      rw [← Real.exp_log hG_pos, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [hlogG_ge, show t * (R_t - A) + Real.log G = Real.log G + t * R_t - A * t by ring])
    calc Real.exp (-(Real.exp (2 * t * H n) * t ^ 2 / 2) - A * t) / 2
        = Real.exp (-(Real.exp (2 * t * H n) * t ^ 2 / 2) - A * t) * (1 / 2) := by ring
      _ ≤ (Real.exp (t * (R_t - A)) * G) * (1 - C_kern * V_t / (2 * A ^ 2)) :=
          mul_le_mul h1 hfactor_ge (by norm_num) (mul_nonneg (Real.exp_pos _).le hG_pos.le)
      _ ≤ E := htilt_n
  clear hcalc htilt_n hlogG_ge hfactor_ge hVt_le hG_pos hG_i_pos hΔ_ge hsum_deg
  have hE_pos : 0 < E := lt_of_lt_of_le (div_pos (Real.exp_pos _) (by norm_num)) hE_lower
  have hlogE_lower : -1 / 2 - ε < Real.log E / (x n) ^ 2 := by
    have h1 : -(Real.exp (2 * t * H n) * t ^ 2 / 2) - A * t - Real.log 2 ≤ Real.log E := by
      have := Real.log_le_log (div_pos (Real.exp_pos _) (by norm_num)) hE_lower
      rwa [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at this
    have hdiv : (-(Real.exp (2 * t * H n) * t ^ 2 / 2) - A * t - Real.log 2) / (x n) ^ 2 ≤
        Real.log E / (x n) ^ 2 := div_le_div_of_nonneg_right h1 hx2_pos.le
    have htx : (t / x n) ^ 2 ≤ 1 + ε / 4 := by
      have hrat : t / x n = 1 + (A + 1) / x n := by dsimp only [t]; field_simp [hx_pos.ne']; ring
      rw [hrat]
      have hr1 : (A + 1) / x n ≤ ε / 16 := hx_rat.trans (min_le_left _ _)
      have hr2 : (A + 1) / x n ≤ 1 / 4 := hx_rat.trans (min_le_right _ _)
      have hr0 : 0 ≤ (A + 1) / x n := div_nonneg (by linarith only [hA_pos]) hx_pos.le
      have hsq : ((A + 1) / x n) ^ 2 ≤ (1 / 4) * (ε / 16) := by
        rw [sq]; exact mul_le_mul hr2 hr1 hr0 (by norm_num)
      have hexp : (1 + (A + 1) / x n) ^ 2 = 1 + 2 * ((A + 1) / x n) + ((A + 1) / x n) ^ 2 := by ring
      linarith only [hr1, hsq, hexp, hε]
    have hprod_le : Real.exp (2 * t * H n) * (t / x n) ^ 2 / 2 ≤ 1 / 2 + ε / 2 := by
      have h1' : (1 + ε / 4) * (1 + ε / 4) ≤ 1 + ε := by nlinarith only [hε, hε1]
      have h2' : Real.exp (2 * t * H n) * (t / x n) ^ 2 ≤ (1 + ε / 4) * (1 + ε / 4) :=
        mul_le_mul hexp_2tH htx (sq_nonneg _) (by linarith only [hε])
      linarith only [h1', h2']
    have hrew : (-(Real.exp (2 * t * H n) * t ^ 2 / 2) - A * t - Real.log 2) / (x n) ^ 2 =
        -(Real.exp (2 * t * H n) * (t / x n) ^ 2 / 2) - (A * t + Real.log 2) / (x n) ^ 2 := by
      field_simp [hx_pos.ne']; ring
    rw [hrew] at hdiv
    linarith only [hdiv, hprod_le, hx_lin, hε]
  -- Upper bound on E via smoothing_estimate at y = x n / (1 - η)
  set y := x n / (1 - η)
  have h1mη : 0 < 1 - η := by linarith only [hη1]
  have hy2 : 2 ≤ y := by
    dsimp only [y]; rw [le_div_iff₀ h1mη]; linarith only [hx2, hη0]
  have hyH : y * H n ≤ c_sm := by
    dsimp only [y]; rw [div_mul_eq_mul_div, div_le_iff₀ h1mη]; exact hxH_sm
  have hsm_n := hsmooth h_w b_a hhw hb0 hb1 (V := 1) (H := H n) (x := y)
    zero_le_one le_rfl (hH0 n) hV_eq.le (fun i => by rw [hs_eq]; exact hH n i) hy2 hyH
  have hdeg_eq : totalS h_w b_a + (1 - η) * y = totalS h_w b_a + x n := by
    dsimp only [y]; rw [mul_div_cancel₀ _ h1mη.ne']
  rw [hdeg_eq] at hsm_n
  have hE_upper : E ≤ C_sm * Real.exp ((-1 + 1 / 2 + 3 * η) * y ^ 2) :=
    (approxError_le_prob hd_nonneg).trans hsm_n
  have hlogE_upper : Real.log E / (x n) ^ 2 < -1 / 2 + ε := by
    have h1 := Real.log_le_log hE_pos hE_upper
    rw [Real.log_mul hC_sm.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
    have hdiv := div_le_div_of_nonneg_right h1 hx2_pos.le
    have hyx : (-1 + 1 / 2 + 3 * η) * y ^ 2 / (x n) ^ 2 = (-1 / 2 + 3 * η) / (1 - η) ^ 2 := by
      dsimp only [y]; field_simp [hx_pos.ne', h1mη.ne']; ring
    rw [add_div, hyx] at hdiv
    have hη_bd : (-1 / 2 + 3 * η) / (1 - η) ^ 2 ≤ -1 / 2 + 4 * η := by
      rw [div_le_iff₀ (sq_pos_of_pos h1mη)]
      have hη16 : η ≤ 1 / 16 := min_le_left _ _
      have h3 : 0 ≤ η ^ 3 := pow_nonneg hη0.le 3
      have hsq : η ^ 2 ≤ η / 16 := by nlinarith only [hη0, hη16]
      have hexp : (-1 / 2 + 4 * η) * (1 - η) ^ 2 = -1 / 2 + 5 * η - (17 / 2) * η ^ 2 + 4 * η ^ 3 := by ring
      linarith only [hexp, hsq, h3, hη0]
    have hη_eps : 5 * η ≤ ε / 2 := by
      have : η ≤ ε / 10 := min_le_right _ _
      linarith only [this]
    linarith only [hdiv, hx_Csm, hη_bd, hη_eps, hε]
  rw [abs_lt]
  constructor <;> linarith only [hlogE_lower, hlogE_upper]

/-! ## Section 6: Converse under infinitesimality -/

/-- Extract a strictly increasing subsequence from a frequently-true predicate on `ℕ`. -/
private lemma subseq_of_frequently {P : ℕ → Prop} (hP : ∀ N : ℕ, ∃ n ≥ N, P n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, P (φ k) := by
  classical
  let next : ℕ → ℕ := fun N => Classical.choose (hP N)
  have hnext_ge : ∀ N, N ≤ next N := fun N => (Classical.choose_spec (hP N)).1
  have hnext_P : ∀ N, P (next N) := fun N => (Classical.choose_spec (hP N)).2
  let φ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev => next (prev + 1))
  have hmono : StrictMono φ := strictMono_nat_of_lt_succ fun k =>
    lt_of_lt_of_le (Nat.lt_succ_self (φ k)) (hnext_ge (φ k + 1))
  have hφP : ∀ k, P (φ k) := fun k => by cases k <;> exact hnext_P _
  exact ⟨φ, hmono, hφP⟩

/-- Greedy partition of a finite set with small nonnegative weights into `m` pairwise disjoint
subsets each carrying at least `c₀ / (2 m)` of the total weight `≥ c₀`. -/
private lemma greedy_partition {I : Type} [DecidableEq I] {B : Finset I} {a : I → ℝ}
    (_ha0 : ∀ i ∈ B, 0 ≤ a i) {m : ℕ} (hm : 1 ≤ m) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hsum : c₀ ≤ ∑ i ∈ B, a i) (hmax : ∀ i ∈ B, a i ≤ c₀ / (2 * m)) :
    ∃ G : Fin m → Finset I,
      (∀ r, G r ⊆ B) ∧
      (∀ r₁ r₂, r₁ ≠ r₂ → Disjoint (G r₁) (G r₂)) ∧
      (∀ r, c₀ / (2 * m) ≤ ∑ i ∈ G r, a i) := by
  have hthresh : 0 < c₀ / (2 * (m : ℝ)) := by positivity
  -- Helper: from any R ⊆ B with sum ≥ c₀ / (2 m), extract S ⊆ R with c₀ / (2 m) ≤ sum S ≤ c₀ / m
  have hextract : ∀ R : Finset I, R ⊆ B → c₀ / (2 * (m : ℝ)) ≤ ∑ i ∈ R, a i →
      ∃ S : Finset I, S ⊆ R ∧ c₀ / (2 * (m : ℝ)) ≤ ∑ i ∈ S, a i ∧
        ∑ i ∈ S, a i ≤ c₀ / (m : ℝ) := by
    intro R
    induction hcard : R.card using Nat.strong_induction_on generalizing R with
    | _ n ih =>
      intro hRB hRsum
      by_cases hle : ∑ i ∈ R, a i ≤ c₀ / (m : ℝ)
      · exact ⟨R, Finset.Subset.rfl, hRsum, hle⟩
      · have hgt : c₀ / (m : ℝ) < ∑ i ∈ R, a i := not_le.mp hle
        have hRne : R.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hRsum
          linarith
        obtain ⟨i₀, hi₀R⟩ := hRne
        have ha_le : a i₀ ≤ c₀ / (2 * (m : ℝ)) := hmax i₀ (hRB hi₀R)
        have herase_sum : c₀ / (2 * (m : ℝ)) ≤ ∑ i ∈ R.erase i₀, a i := by
          have hadd := Finset.add_sum_erase R a hi₀R
          have hhalf : c₀ / (2 * (m : ℝ)) + c₀ / (2 * (m : ℝ)) = c₀ / (m : ℝ) := by ring
          linarith
        have hcard_lt : (R.erase i₀).card < n := by
          rw [← hcard]; exact Finset.card_erase_lt_of_mem hi₀R
        obtain ⟨S, hSR, hS1, hS2⟩ := ih (R.erase i₀).card hcard_lt (R.erase i₀) rfl
          ((Finset.erase_subset i₀ R).trans hRB) herase_sum
        exact ⟨S, hSR.trans (Finset.erase_subset i₀ R), hS1, hS2⟩
  -- Build k ≤ m pairwise disjoint subsets by induction on k
  have hbuild : ∀ k : ℕ, k ≤ m →
      ∃ G : Fin k → Finset I,
        (∀ r, G r ⊆ B) ∧
        (∀ r₁ r₂, r₁ ≠ r₂ → Disjoint (G r₁) (G r₂)) ∧
        (∀ r, c₀ / (2 * (m : ℝ)) ≤ ∑ i ∈ G r, a i ∧ ∑ i ∈ G r, a i ≤ c₀ / (m : ℝ)) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨Fin.elim0, fun r => r.elim0, fun r => r.elim0, fun r => r.elim0⟩
    | succ k ih =>
      intro hkm
      obtain ⟨G, hGB, hGdisj, hGsum⟩ := ih (Nat.le_of_succ_le hkm)
      let U : Finset I := Finset.univ.biUnion G
      have hU_sub : U ⊆ B := Finset.biUnion_subset.mpr fun r _ => hGB r
      have hU_sum : ∑ i ∈ U, a i ≤ (k : ℝ) * (c₀ / (m : ℝ)) := by
        have h1 : ∑ i ∈ U, a i = ∑ r : Fin k, ∑ i ∈ G r, a i :=
          Finset.sum_biUnion fun r₁ _ r₂ _ hne => hGdisj r₁ r₂ hne
        rw [h1]
        calc ∑ r : Fin k, ∑ i ∈ G r, a i
            ≤ ∑ _r : Fin k, (c₀ / (m : ℝ)) := Finset.sum_le_sum fun r _ => (hGsum r).2
          _ = (k : ℝ) * (c₀ / (m : ℝ)) := by simp
      have hrem_sum : c₀ / (2 * (m : ℝ)) ≤ ∑ i ∈ B \ U, a i := by
        have hsplit := Finset.sum_sdiff hU_sub (f := a)
        have hk_le : ((k : ℝ) + 1) ≤ (m : ℝ) := by exact_mod_cast hkm
        have h1 : c₀ / (m : ℝ) ≤ c₀ - (k : ℝ) * (c₀ / (m : ℝ)) := by
          have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
          have hsub : c₀ - (k : ℝ) * (c₀ / (m : ℝ)) = ((m : ℝ) - (k : ℝ)) * (c₀ / (m : ℝ)) := by
            field_simp [hm_pos.ne']
          rw [hsub]
          have h1le : (1 : ℝ) ≤ (m : ℝ) - (k : ℝ) := by linarith
          nlinarith [div_pos hc₀ hm_pos]
        have h2 : c₀ / (2 * (m : ℝ)) ≤ c₀ / (m : ℝ) := by
          have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
          rw [div_le_div_iff₀ (by positivity) hm_pos]; nlinarith
        linarith
      obtain ⟨S, hSR, hS1, hS2⟩ := hextract (B \ U) Finset.sdiff_subset hrem_sum
      let G' : Fin (k + 1) → Finset I := Fin.snoc G S
      refine ⟨G', fun r => ?_, fun r₁ r₂ => ?_, fun r => ?_⟩
      · refine Fin.lastCases ?_ (fun r₀ => ?_) r
        · simpa [G'] using hSR.trans Finset.sdiff_subset
        · simpa [G'] using hGB r₀
      · refine Fin.lastCases ?_ (fun r₁₀ => ?_) r₁
        · refine Fin.lastCases (fun h => absurd rfl h) (fun r₂₀ _ => ?_) r₂
          simp only [G', Fin.snoc_last, Fin.snoc_castSucc]
          exact Finset.disjoint_of_subset_left hSR
            (Finset.disjoint_of_subset_right (Finset.subset_biUnion_of_mem G (Finset.mem_univ r₂₀))
              Finset.sdiff_disjoint)
        · refine Fin.lastCases ?_ (fun r₂₀ h => ?_) r₂
          · intro _
            simp only [G', Fin.snoc_last, Fin.snoc_castSucc]
            exact (Finset.disjoint_of_subset_left hSR
              (Finset.disjoint_of_subset_right (Finset.subset_biUnion_of_mem G (Finset.mem_univ r₁₀))
                Finset.sdiff_disjoint)).symm
          · simp only [G', Fin.snoc_castSucc]
            exact hGdisj r₁₀ r₂₀ fun heq => h (congrArg Fin.castSucc heq)
      · refine Fin.lastCases ?_ (fun r₀ => ?_) r
        · simpa [G'] using ⟨hS1, hS2⟩
        · simpa [G'] using hGsum r₀
  obtain ⟨G, hGB, hGdisj, hGsum⟩ := hbuild m le_rfl
  exact ⟨G, hGB, hGdisj, fun r => (hGsum r).1⟩

/-- Odd total-variation test on a block of coordinates: `g(x) = sign(μ(x) - μ(-x))` has
`|g| ≤ 1`, `walshCoeff g ∅ = 0`, and `E_μ[g] ≥ 1 - ∏ s_i`. -/
private lemma odd_tv_test {I : Type} [Fintype I] {b : I → ℝ}
    (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, b i ≤ 1) :
    ∃ g : Cube I → ℝ,
      (∀ x, |g x| ≤ 1) ∧
      walshCoeff g ∅ = 0 ∧
      1 - ∏ i : I, coordS b i ≤ unifAvg (fun x => prodDensity b x * g x) := by
  let negX : Cube I → Cube I := fun x i => !(x i)
  have hneg_inv : Function.Involutive negX := fun x => by ext i; simp [negX]
  let g : Cube I → ℝ := fun x =>
    if prodDensity b (negX x) < prodDensity b x then 1
    else if prodDensity b x < prodDensity b (negX x) then -1
    else 0
  have hg_bd : ∀ x, |g x| ≤ 1 := fun x => by
    dsimp only [g]; split_ifs <;> norm_num
  have hg_odd : ∀ x, g (negX x) = -g x := fun x => by
    dsimp only [g]
    rw [hneg_inv x]
    by_cases h1 : prodDensity b (negX x) < prodDensity b x
    · have h2 : ¬ prodDensity b x < prodDensity b (negX x) := not_lt.mpr h1.le
      simp [h1, h2]
    · by_cases h2 : prodDensity b x < prodDensity b (negX x)
      · simp [h1, h2]
      · simp [h1, h2]
  have havg_neg : ∀ f : Cube I → ℝ, unifAvg (fun x => f (negX x)) = unifAvg f := fun f => by
    unfold unifAvg; congr 1; exact Fintype.sum_equiv hneg_inv.toPerm _ _ fun _ => rfl
  have hg_zero : walshCoeff g ∅ = 0 := by
    unfold walshCoeff
    have hw0 : ∀ x, walsh (∅ : Finset I) x = 1 := fun x => by simp [walsh]
    simp_rw [hw0, mul_one]
    have heq : unifAvg g = -unifAvg g := by
      conv_lhs => rw [← havg_neg g]
      have hneg : (fun x => g (negX x)) = fun x => (-1 : ℝ) * g x := by ext x; rw [hg_odd]; ring
      rw [hneg, unifAvg_mul_left]; ring
    linarith
  have htv : 1 - ∏ i : I, coordS b i ≤ unifAvg (fun x => prodDensity b x * g x) := by
    have havg_eq : 2 * unifAvg (fun x => prodDensity b x * g x) =
        unifAvg (fun x => |prodDensity b x - prodDensity b (negX x)|) := by
      have h1 : unifAvg (fun x => prodDensity b x * g x) =
          unifAvg (fun x => -prodDensity b (negX x) * g x) := by
        rw [← havg_neg (fun x => prodDensity b x * g x)]
        congr 1; ext x; rw [hg_odd]; ring
      have h2 : 2 * unifAvg (fun x => prodDensity b x * g x) =
          unifAvg (fun x => (prodDensity b x - prodDensity b (negX x)) * g x) := by
        have hsub : (fun x => (prodDensity b x - prodDensity b (negX x)) * g x) =
            fun x => prodDensity b x * g x + (-prodDensity b (negX x) * g x) := by ext x; ring
        rw [hsub, unifAvg_add, ← h1]; ring
      rw [h2]; congr 1; ext x; dsimp only [g]
      by_cases hlt : prodDensity b (negX x) < prodDensity b x
      · rw [ite_eq_left hlt, mul_one, abs_of_pos (by linarith)]
      · rw [ite_eq_right hlt]
        by_cases hgt : prodDensity b x < prodDensity b (negX x)
        · rw [ite_eq_left hgt, mul_neg_one, abs_of_neg (by linarith)]
        · rw [ite_eq_right hgt, mul_zero]
          have heq : prodDensity b x = prodDensity b (negX x) :=
            le_antisymm (not_lt.mp hlt) (not_lt.mp hgt)
          rw [heq, sub_self, abs_zero]
    have hb_abs : ∀ i, |b i| ≤ 1 := fun i => by rw [abs_of_nonneg (hb0 i)]; exact hb1 i
    have hpt : ∀ x : Cube I,
        prodDensity b x + prodDensity b (negX x) - 2 * ∏ i : I, coordS b i ≤
          |prodDensity b x - prodDensity b (negX x)| := by
      intro x
      have hu : 0 ≤ prodDensity b x := prodDensity_nonneg hb_abs x
      have hv : 0 ≤ prodDensity b (negX x) := prodDensity_nonneg hb_abs (negX x)
      have hprod_sqrt : Real.sqrt (prodDensity b x * prodDensity b (negX x)) =
          ∏ i : I, coordS b i := by
        have hmul : prodDensity b x * prodDensity b (negX x) = ∏ i : I, (1 - (b i) ^ 2) := by
          unfold prodDensity; rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          have hneg_bit : bit i (negX x) = -bit i x := by
            simp only [bit, negX]; cases x i <;> simp [sgn]
          rw [hneg_bit]
          have hsq := sgn_sq (x i)
          have hsq' : (bit i x) ^ 2 = 1 := hsq
          nlinarith
        rw [hmul]
        symm
        have hprod_sq : (∏ i : I, coordS b i) ^ 2 = ∏ i : I, (1 - (b i) ^ 2) := by
          rw [← Finset.prod_pow]
          refine Finset.prod_congr rfl fun i _ => Real.sq_sqrt (by nlinarith [hb0 i, hb1 i])
        have hnn : 0 ≤ ∏ i : I, coordS b i := Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _
        exact ((Real.sqrt_eq_iff_eq_sq (by rw [← hmul]; exact mul_nonneg hu hv) hnn).mpr hprod_sq.symm).symm
      have hmin : min (prodDensity b x) (prodDensity b (negX x)) ≤ ∏ i : I, coordS b i := by
        rw [← hprod_sqrt]
        refine Real.le_sqrt_of_sq_le ?_
        rw [sq]
        exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min hu hv) hu
      have habs : |prodDensity b x - prodDensity b (negX x)| =
          prodDensity b x + prodDensity b (negX x) - 2 * min (prodDensity b x) (prodDensity b (negX x)) := by
        rcases le_total (prodDensity b x) (prodDensity b (negX x)) with h | h
        · rw [abs_of_nonpos (by linarith), min_eq_left h]; ring
        · rw [abs_of_nonneg (by linarith), min_eq_right h]; ring
      linarith
    have havg_pt := unifAvg_mono hpt
    rw [unifAvg_sub, unifAvg_add, unifAvg_prodDensity, havg_neg (prodDensity b),
      unifAvg_prodDensity, unifAvg_const] at havg_pt
    linarith
  exact ⟨g, hg_bd, hg_zero, htv⟩

/-- `ℓ₁` distance from uniform `1` to `prodDensity b`: at most `√(exp(∑ b_i²) - 1)`. -/
private lemma l1_const_one_prodDensity_le {I : Type} [Fintype I] (b : I → ℝ) :
    unifAvg (fun x => |(1 : ℝ) - prodDensity b x|) ≤
      Real.sqrt (Real.exp (∑ i : I, (b i) ^ 2) - 1) := by
  have hL2 : unifAvg (fun x => ((1 : ℝ) - prodDensity b x) ^ 2) =
      (∏ i : I, (1 + (b i) ^ 2)) - 1 := by
    have hexp : (fun x => ((1 : ℝ) - prodDensity b x) ^ 2) =
        fun x => (prodDensity b x) ^ 2 - 2 * prodDensity b x + 1 := by ext x; ring
    rw [hexp, unifAvg_add, unifAvg_sub, unifAvg_mul_left, unifAvg_prodDensity, unifAvg_const]
    have hsq : unifAvg (fun x => (prodDensity b x) ^ 2) = ∏ i : I, (1 + (b i) ^ 2) := by
      have h1 : (fun x : Cube I => (prodDensity b x) ^ 2) =
          fun x => ∏ i : I, (1 + b i * sgn (x i)) ^ 2 := by
        ext x; unfold prodDensity; rw [Finset.prod_pow]; rfl
      rw [h1, unifAvg_prod_factor_real (fun i c => (1 + b i * sgn c) ^ 2)]
      refine Finset.prod_congr rfl fun i _ => by simp [sgn]; ring
    rw [hsq]; ring
  have hCS : (unifAvg (fun x => |(1 : ℝ) - prodDensity b x|)) ^ 2 ≤
      unifAvg (fun x => ((1 : ℝ) - prodDensity b x) ^ 2) := by
    unfold unifAvg; simp only [smul_eq_mul]
    have hsum := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Cube I))
      (fun _ => (1 : ℝ)) (fun x => |(1 : ℝ) - prodDensity b x|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      sq_abs] at hsum
    have hpos : (0 : ℝ) < Fintype.card (Cube I) := card_cube_pos I
    calc ((Fintype.card (Cube I) : ℝ)⁻¹ * ∑ x, |1 - prodDensity b x|) ^ 2
        = ((Fintype.card (Cube I) : ℝ)⁻¹) ^ 2 * (∑ x, |1 - prodDensity b x|) ^ 2 := by ring
      _ ≤ ((Fintype.card (Cube I) : ℝ)⁻¹) ^ 2 *
          ((Fintype.card (Cube I) : ℝ) * ∑ x, (1 - prodDensity b x) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (Fintype.card (Cube I) : ℝ)⁻¹ * ∑ x, (1 - prodDensity b x) ^ 2 := by
          field_simp [hpos.ne']
  have hprod_le : ∏ i : I, (1 + (b i) ^ 2) ≤ Real.exp (∑ i : I, (b i) ^ 2) := by
    rw [Real.exp_sum]
    exact prod_le_prod_nonneg Finset.univ (fun i _ => by positivity)
      (fun i _ => by linarith [Real.add_one_le_exp ((b i) ^ 2)])
  refine Real.le_sqrt_of_sq_le ?_
  linarith [hCS, hL2, hprod_le]

/-- Equivalence splitting `Cube I` along a decidable predicate `P : I → Prop`. -/
private def cubeSplitEquiv {I : Type} (P : I → Prop) [DecidablePred P] :
    Cube I ≃ Cube {i : I // P i} × Cube {i : I // ¬ P i} where
  toFun x := (fun i => x i.1, fun i => x i.1)
  invFun p i := if h : P i then p.1 ⟨i, h⟩ else p.2 ⟨i, h⟩
  left_inv x := by ext i; dsimp; split_ifs <;> rfl
  right_inv p := by
    ext i <;> dsimp
    · exact dite_eq_left i.2
    · exact dite_eq_right i.2

/-- Product factorization of `unifAvg` across a predicate split `P / ¬P`. -/
private lemma unifAvg_split {I : Type} [Fintype I] (P : I → Prop) [DecidablePred P]
    (f₁ : Cube {i : I // P i} → ℝ) (f₂ : Cube {i : I // ¬ P i} → ℝ) :
    unifAvg (fun x : Cube I => f₁ (fun i => x i.1) * f₂ (fun i => x i.1)) =
      unifAvg f₁ * unifAvg f₂ := by
  classical
  let e := cubeSplitEquiv P
  have hcard : (Fintype.card (Cube I) : ℝ) =
      (Fintype.card (Cube {i : I // P i}) : ℝ) * (Fintype.card (Cube {i : I // ¬ P i}) : ℝ) := by
    rw [Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul]
  unfold unifAvg
  simp only [smul_eq_mul]
  rw [hcard, mul_inv, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hterm : ∀ (y : Cube {i : I // P i}) (z : Cube {i : I // ¬ P i}),
      f₁ (fun i => e.symm (y, z) i.1) * f₂ (fun i => e.symm (y, z) i.1) = f₁ y * f₂ z := by
    intro y z
    have h1 : (fun i : {i : I // P i} => e.symm (y, z) i.1) = y := by
      ext i; exact dite_eq_left i.2
    have h2 : (fun i : {i : I // ¬ P i} => e.symm (y, z) i.1) = z := by
      ext i; exact dite_eq_right i.2
    rw [h1, h2]
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
  convert (show ((Fintype.card (Cube {i : I // P i}) : ℝ)⁻¹ * (Fintype.card (Cube {i : I // ¬ P i}) : ℝ)⁻¹) *
      ((∑ y : Cube {i : I // P i}, f₁ y) * ∑ z : Cube {i : I // ¬ P i}, f₂ z) =
      ((Fintype.card (Cube {i : I // P i}) : ℝ)⁻¹ * ∑ y : Cube {i : I // P i}, f₁ y) *
      ((Fintype.card (Cube {i : I // ¬ P i}) : ℝ)⁻¹ * ∑ z : Cube {i : I // ¬ P i}, f₂ z) by ring)

/-- Walsh coefficient factorization across a predicate split `P / ¬P`. -/
private lemma walshCoeff_split {I : Type} [Fintype I] (P : I → Prop) [DecidablePred P]
    (f₁ : Cube {i : I // P i} → ℝ) (f₂ : Cube {i : I // ¬ P i} → ℝ) (J : Finset I) :
    walshCoeff (fun x : Cube I => f₁ (fun i => x i.1) * f₂ (fun i => x i.1)) J =
      walshCoeff f₁ (Finset.univ.filter fun i : {i : I // P i} => i.1 ∈ J) *
      walshCoeff f₂ (Finset.univ.filter fun i : {i : I // ¬ P i} => i.1 ∈ J) := by
  classical
  have hwalsh : ∀ x : Cube I,
      walsh J x =
        walsh (Finset.univ.filter fun i : {i : I // P i} => i.1 ∈ J) (fun i => x i.1) *
        walsh (Finset.univ.filter fun i : {i : I // ¬ P i} => i.1 ∈ J) (fun i => x i.1) := by
    intro x
    unfold walsh
    rw [← Finset.prod_filter_mul_prod_filter_not J P]
    congr 1
    · symm
      refine Finset.prod_nbij Subtype.val (fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hi, i.2⟩))
        (fun _ _ _ _ h => Subtype.ext h)
        (fun i hi => by
          have h' := Finset.mem_filter.mp (Finset.mem_coe.mp hi)
          exact ⟨⟨i, h'.2⟩, by simp [h'.1], rfl⟩)
        (fun _ _ => rfl)
    · symm
      refine Finset.prod_nbij Subtype.val (fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hi, i.2⟩))
        (fun _ _ _ _ h => Subtype.ext h)
        (fun i hi => by
          have h' := Finset.mem_filter.mp (Finset.mem_coe.mp hi)
          exact ⟨⟨i, h'.2⟩, by simp [h'.1], rfl⟩)
        (fun _ _ => rfl)
  unfold walshCoeff
  have hrew : (fun x : Cube I => f₁ (fun i => x i.1) * f₂ (fun i => x i.1) * walsh J x) =
      fun x => (f₁ (fun i => x i.1) * walsh (Finset.univ.filter fun i : {i : I // P i} => i.1 ∈ J) (fun i => x i.1)) *
               (f₂ (fun i => x i.1) * walsh (Finset.univ.filter fun i : {i : I // ¬ P i} => i.1 ∈ J) (fun i => x i.1)) := by
    ext x; rw [hwalsh x]; ring
  rw [hrew, unifAvg_split P
    (fun y => f₁ y * walsh (Finset.univ.filter fun i : {i : I // P i} => i.1 ∈ J) y)
    (fun z => f₂ z * walsh (Finset.univ.filter fun i : {i : I // ¬ P i} => i.1 ∈ J) z)]

/-- Product density factorization across a predicate split `P / ¬P`. -/
private lemma prodDensity_split {I : Type} [Fintype I] (P : I → Prop) [DecidablePred P]
    (b : I → ℝ) (x : Cube I) :
    prodDensity b x =
      prodDensity (fun i : {i : I // P i} => b i.1) (fun i => x i.1) *
      prodDensity (fun i : {i : I // ¬ P i} => b i.1) (fun i => x i.1) := by
  classical
  unfold prodDensity
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ P]
  congr 1
  · symm
    refine Finset.prod_nbij Subtype.val (fun i _ => Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩))
      (fun _ _ _ _ h => Subtype.ext h)
      (fun i hi => ⟨⟨i, (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  · symm
    refine Finset.prod_nbij Subtype.val (fun i _ => Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩))
      (fun _ _ _ _ h => Subtype.ext h)
      (fun i hi => ⟨⟨i, (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)

/-- Reindexing invariance of `unifAvg` under a bijection `I₁ ≃ I₂`. -/
private lemma unifAvg_equiv {I₁ I₂ : Type} [Fintype I₁] [Fintype I₂] (e : I₁ ≃ I₂)
    (f : Cube I₂ → ℝ) :
    unifAvg (fun x : Cube I₁ => f (fun j => x (e.symm j))) = unifAvg f := by
  classical
  let eC : Cube I₁ ≃ Cube I₂ := Equiv.piCongrLeft' (fun _ => Bool) e
  unfold unifAvg; simp only [smul_eq_mul]
  have hcard : (Fintype.card (Cube I₁) : ℝ) = (Fintype.card (Cube I₂) : ℝ) := by
    exact_mod_cast Fintype.card_congr eC
  have hsum : ∑ x : Cube I₁, f (fun j => x (e.symm j)) = ∑ y : Cube I₂, f y :=
    Fintype.sum_equiv eC _ _ fun _ => rfl
  exact congrArg₂ (· * ·) (congrArg Inv.inv (by convert hcard)) (by convert hsum)

/-- Reindexing invariance of `walshCoeff` under a bijection `I₁ ≃ I₂`. -/
private lemma walshCoeff_equiv {I₁ I₂ : Type} [Fintype I₁] [Fintype I₂] (e : I₁ ≃ I₂)
    (f : Cube I₂ → ℝ) (S : Finset I₁) :
    walshCoeff (fun x : Cube I₁ => f (fun j => x (e.symm j))) S =
      walshCoeff f (S.map e.toEmbedding) := by
  unfold walshCoeff
  have heq : (fun x : Cube I₁ => f (fun j => x (e.symm j)) * walsh S x) =
      fun x => (fun y : Cube I₂ => f y * walsh (S.map e.toEmbedding) y) (fun j => x (e.symm j)) := by
    ext x; congr 1; unfold walsh; rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun i _ => by simp [bit]
  rw [heq]
  exact unifAvg_equiv e (fun y : Cube I₂ => f y * walsh (S.map e.toEmbedding) y)

/-- Reindexing invariance of `prodDensity` under a bijection `I₁ ≃ I₂`. -/
private lemma prodDensity_equiv {I₁ I₂ : Type} [Fintype I₁] [Fintype I₂] (e : I₁ ≃ I₂)
    (b : I₂ → ℝ) (x : Cube I₁) :
    prodDensity (fun i => b (e i)) x = prodDensity b (fun j => x (e.symm j)) := by
  unfold prodDensity
  refine Fintype.prod_equiv e _ _ fun i => by simp [bit]

set_option maxHeartbeats 800000 in
/-- Case 1 block-product test: given `m` pairwise disjoint subsets `G r ⊆ B` each with `b`-mass
at least `s_min` and `w_i ≥ δ` on `B`, together with `finite_parity_test` on `Bᶜ`, we obtain
a lower bound `(7/8) * (1 - exp(-s_min / 2))^m` at degree `S + (m * δ - 1/δ - A - 1)`. -/
private lemma band_product_lower_bound {I : Type} [Fintype I]
    {w b : I → ℝ} (hw : ∀ i, 0 < w i) (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, b i ≤ 1)
    (hV : ∑ i : I, (w i) ^ 2 * (b i) ^ 2 = 1)
    {B : Finset I} {δ : ℝ} (hδ : 0 < δ) (hB_lo : ∀ i ∈ B, δ ≤ w i)
    {m : ℕ} {s_min : ℝ} (hs_min : 0 < s_min)
    (G : Fin m → Finset I) (hGB : ∀ r, G r ⊆ B)
    (hGdisj : ∀ r₁ r₂, r₁ ≠ r₂ → Disjoint (G r₁) (G r₂))
    (hGsum : ∀ r, s_min ≤ ∑ i ∈ G r, (b i) ^ 2)
    {C_kern A : ℝ} (hCk : 0 < C_kern) (hA : 0 < A) (hA2 : C_kern / (2 * A ^ 2) ≤ 1 / 8)
    (hfpt : ∀ {J : Type} [Fintype J] {w' b' : J → ℝ},
      (∀ i, 0 < w' i) → (∀ i, 0 ≤ b' i) → (∀ i, b' i ≤ 1) →
      ∃ g : Cube J → ℝ, (∀ x, |g x| ≤ 1) ∧ HasWeightedDeg w' (totalR w' b' + A) g ∧
        1 - C_kern * (∑ i : J, w' i ^ 2 * b' i ^ 2) / (2 * A ^ 2) ≤
          unifAvg (fun x => prodDensity b' x * walsh Finset.univ x * g x))
    (conv : Convention) :
    let z : ℝ := (m : ℝ) * δ - 1 / δ - A - 1
    0 ≤ totalS w b + z →
    (7 / 8 : ℝ) * (1 - Real.exp (-s_min / 2)) ^ m ≤ approxError conv w b (totalS w b + z) := by
  classical
  intro z hdz
  -- Step 1: Build the product of odd TV tests on U_k = ⋃_{r < k} G r by induction on k ≤ m
  let U : ℕ → Finset I := fun k => (Finset.univ.filter fun r : Fin m => (r : ℕ) < k).biUnion G
  have hU_sub : ∀ k, U k ⊆ B := fun k => Finset.biUnion_subset.mpr fun r _ => hGB r
  have hblocks : ∀ k : ℕ, (hk : k ≤ m) →
      ∃ f : Cube {i : I // i ∈ U k} → ℝ,
        (∀ x, |f x| ≤ 1) ∧
        (∀ J : Finset {i : I // i ∈ U k},
          walshCoeff f J ≠ 0 → ∀ r : Fin m, (r : ℕ) < k → ∃ i ∈ J, i.1 ∈ G r) ∧
        (1 - Real.exp (-s_min / 2)) ^ k ≤
          unifAvg (fun x => prodDensity (fun i : {i : I // i ∈ U k} => b i.1) x * f x) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ => 1, fun _ => by simp, fun _ _ r hr => absurd hr (Nat.not_lt_zero _), ?_⟩
      simp [unifAvg_prodDensity]
    | succ k ih =>
      intro hkm
      obtain ⟨f_prev, hf_bd, hf_supp, hf_corr⟩ := ih (Nat.le_of_succ_le hkm)
      let r₀ : Fin m := ⟨k, hkm⟩
      let P : {i : I // i ∈ U (k + 1)} → Prop := fun i => i.1 ∈ G r₀
      -- Equivalences: {i : U(k+1) // P i} ≃ {i : I // i ∈ G r₀} and {i : U(k+1) // ¬ P i} ≃ {i : I // i ∈ U k}
      have hGr₀_sub : G r₀ ⊆ U (k + 1) :=
        Finset.subset_biUnion_of_mem G (by simp [r₀])
      have hUk_sub : U k ⊆ U (k + 1) :=
        Finset.biUnion_subset_biUnion_of_subset_left G fun r hr => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; omega
      have hdisj_k : Disjoint (G r₀) (U k) := by
        rw [Finset.disjoint_biUnion_right]
        intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        exact hGdisj r₀ r (fun heq => by have := congrArg Fin.val heq; dsimp [r₀] at this; omega)
      have hnotP_mem : ∀ i : {i : I // i ∈ U (k + 1)}, ¬ P i → i.1 ∈ U k := by
        intro i hi
        have hmem := Finset.mem_biUnion.mp i.2
        obtain ⟨r, hr, hir⟩ := hmem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        have hlt : (r : ℕ) < k := by
          by_contra hge
          have heq : r = r₀ := Fin.ext (by dsimp [r₀]; omega)
          dsimp only [P] at hi
          exact hi (by rw [← heq]; exact hir)
        exact Finset.mem_biUnion.mpr ⟨r, by simp [hlt], hir⟩
      obtain ⟨g_r, hg_bd, hg_zero, hg_tv⟩ :=
        odd_tv_test (I := {i : {i : I // i ∈ U (k + 1)} // P i})
          (b := fun i => b i.1.1) (fun i => hb0 i.1.1) (fun i => hb1 i.1.1)
      -- Bound 1 - ∏ coordS ≥ 1 - exp(-s_min / 2)
      have htv_lb : 1 - Real.exp (-s_min / 2) ≤
          unifAvg (fun x => prodDensity (fun i : {i : {i : I // i ∈ U (k + 1)} // P i} => b i.1.1) x * g_r x) := by
        have hprod_le : ∏ i : {i : {i : I // i ∈ U (k + 1)} // P i}, coordS (fun j => b j.1.1) i ≤
            Real.exp (-s_min / 2) := by
          have h1 : ∀ i : {i : {i : I // i ∈ U (k + 1)} // P i},
              coordS (fun j => b j.1.1) i ≤ Real.exp (-(b i.1.1) ^ 2 / 2) := by
            intro i
            have hsq : (coordS (fun j => b j.1.1) i) ^ 2 = 1 - (b i.1.1) ^ 2 :=
              Real.sq_sqrt (by nlinarith [hb0 i.1.1, hb1 i.1.1])
            have he : 1 - (b i.1.1) ^ 2 ≤ Real.exp (-(b i.1.1) ^ 2) := by
              linarith [Real.add_one_le_exp (-(b i.1.1) ^ 2)]
            have hsq2 : (Real.exp (-(b i.1.1) ^ 2 / 2)) ^ 2 = Real.exp (-(b i.1.1) ^ 2) := by
              rw [sq, ← Real.exp_add]; congr 1; ring
            have hnn := Real.sqrt_nonneg (1 - (b i.1.1) ^ 2)
            nlinarith [Real.exp_pos (-(b i.1.1) ^ 2 / 2)]
          calc ∏ i : {i : {i : I // i ∈ U (k + 1)} // P i}, coordS (fun j => b j.1.1) i
              ≤ ∏ i : {i : {i : I // i ∈ U (k + 1)} // P i}, Real.exp (-(b i.1.1) ^ 2 / 2) :=
                prod_le_prod_nonneg Finset.univ (fun _ _ => Real.sqrt_nonneg _) (fun i _ => h1 i)
            _ = Real.exp (∑ i : {i : {i : I // i ∈ U (k + 1)} // P i}, -(b i.1.1) ^ 2 / 2) :=
                (Real.exp_sum _ _).symm
            _ ≤ Real.exp (-s_min / 2) := by
                apply Real.exp_le_exp.mpr
                have hsum_eq : ∑ i : {i : {i : I // i ∈ U (k + 1)} // P i}, (b i.1.1) ^ 2 =
                    ∑ i ∈ G r₀, (b i) ^ 2 :=
                  Finset.sum_nbij (fun i => i.1.1) (fun i _ => i.2)
                    (fun _ _ _ _ h => Subtype.ext (Subtype.ext h))
                    (fun i hi => ⟨⟨⟨i, hGr₀_sub hi⟩, hi⟩, Finset.mem_univ _, rfl⟩)
                    (fun _ _ => rfl)
                have hneg : ∑ i : {i : {i : I // i ∈ U (k + 1)} // P i}, -(b i.1.1) ^ 2 / 2 =
                    -(∑ i ∈ G r₀, (b i) ^ 2) / 2 := by
                  rw [← hsum_eq, ← Finset.sum_neg_distrib, ← Finset.sum_div]
                rw [hneg]; linarith [hGsum r₀]
        linarith [hg_tv]
      -- Equivalence e_rem : {i : U(k+1) // ¬ P i} ≃ {i : I // i ∈ U k}
      let e_rem : {i : {i : I // i ∈ U (k + 1)} // ¬ P i} ≃ {i : I // i ∈ U k} :=
        { toFun := fun i => ⟨i.1.1, hnotP_mem i.1 i.2⟩
          invFun := fun i => ⟨⟨i.1, hUk_sub i.2⟩, fun hP => Finset.disjoint_left.mp hdisj_k hP i.2⟩
          left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
          right_inv := fun _ => Subtype.ext rfl }
      let f_rem : Cube {i : {i : I // i ∈ U (k + 1)} // ¬ P i} → ℝ :=
        fun z => f_prev (fun j => z (e_rem.symm j))
      let f_new : Cube {i : I // i ∈ U (k + 1)} → ℝ :=
        fun x => g_r (fun i => x i.1) * f_rem (fun i => x i.1)
      refine ⟨f_new, fun x => ?_, fun J hJ r hr => ?_, ?_⟩
      · dsimp only [f_new, f_rem]
        rw [abs_mul]
        calc |g_r _| * |f_prev _| ≤ 1 * 1 := mul_le_mul (hg_bd _) (hf_bd _) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      · dsimp only [f_new] at hJ
        have hsp := walshCoeff_split P g_r f_rem J
        rw [hsp] at hJ
        have h1ne := left_ne_zero_of_mul hJ
        have h2ne := right_ne_zero_of_mul hJ
        by_cases hreq : (r : ℕ) = k
        · have heq : r = r₀ := Fin.ext hreq
          subst heq
          by_contra hnone
          exact h1ne (by
            convert hg_zero
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            intro hiJ; exact hnone ⟨i.1, hiJ, i.2⟩)
        · have hrlt : (r : ℕ) < k := by omega
          -- Transport walshCoeff f_rem to walshCoeff f_prev via e_rem
          let J_prev : Finset {i : I // i ∈ U k} :=
            (Finset.univ.filter fun i : {i : {i : I // i ∈ U (k + 1)} // ¬ P i} => i.1 ∈ J).map e_rem.toEmbedding
          have hprev_ne : walshCoeff f_prev J_prev ≠ 0 := by
            have heq_coeff : ∀ S : Finset {i : {i : I // i ∈ U (k + 1)} // ¬ P i},
                (∀ i, i ∈ S ↔ i.1 ∈ J) → walshCoeff f_rem S = walshCoeff f_prev J_prev := by
              intro S hS
              dsimp only [f_rem]
              rw [walshCoeff_equiv e_rem f_prev S]
              congr 1; ext j
              simp only [J_prev, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨i, hi, rfl⟩; exact ⟨i, (hS i).mp hi, rfl⟩
              · rintro ⟨i, hi, rfl⟩; exact ⟨i, (hS i).mpr hi, rfl⟩
            intro h0
            apply h2ne
            rw [heq_coeff _ fun i => by simp]
            exact h0
          obtain ⟨j, hj_mem, hjG⟩ := hf_supp J_prev hprev_ne r hrlt
          obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj_mem
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact ⟨i.1, hi, hjG⟩
      · -- Correlation lower bound via prodDensity_split + unifAvg_split
        have hrew : (fun x : Cube {i : I // i ∈ U (k + 1)} =>
            prodDensity (fun i : {i : I // i ∈ U (k + 1)} => b i.1) x * f_new x) =
            fun x =>
              (prodDensity (fun i : {i : {i : I // i ∈ U (k + 1)} // P i} => b i.1.1) (fun i => x i.1) *
                g_r (fun i => x i.1)) *
              (prodDensity (fun i : {i : {i : I // i ∈ U (k + 1)} // ¬ P i} => b i.1.1) (fun i => x i.1) *
                f_rem (fun i => x i.1)) := by
          ext x; rw [prodDensity_split P]; dsimp only [f_new]; ring
        rw [hrew, unifAvg_split P
          (fun y => prodDensity (fun i : {i : {i : I // i ∈ U (k + 1)} // P i} => b i.1.1) y * g_r y)
          (fun z => prodDensity (fun i : {i : {i : I // i ∈ U (k + 1)} // ¬ P i} => b i.1.1) z * f_rem z)]
        have hrem_eq : unifAvg (fun z : Cube {i : {i : I // i ∈ U (k + 1)} // ¬ P i} =>
            prodDensity (fun i : {i : {i : I // i ∈ U (k + 1)} // ¬ P i} => b i.1.1) z * f_rem z) =
            unifAvg (fun y : Cube {i : I // i ∈ U k} =>
              prodDensity (fun i : {i : I // i ∈ U k} => b i.1) y * f_prev y) := by
          have hpd : ∀ z : Cube {i : {i : I // i ∈ U (k + 1)} // ¬ P i},
              prodDensity (fun i : {i : {i : I // i ∈ U (k + 1)} // ¬ P i} => b i.1.1) z * f_rem z =
              (fun y : Cube {i : I // i ∈ U k} =>
                prodDensity (fun i : {i : I // i ∈ U k} => b i.1) y * f_prev y) (fun j => z (e_rem.symm j)) := by
            intro z; dsimp only [f_rem]; congr 1
            exact prodDensity_equiv e_rem (fun i : {i : I // i ∈ U k} => b i.1) z
          rw [funext hpd]
          exact unifAvg_equiv e_rem (fun y : Cube {i : I // i ∈ U k} =>
            prodDensity (fun i : {i : I // i ∈ U k} => b i.1) y * f_prev y)
        rw [hrem_eq, pow_succ']
        have h1pos : 0 ≤ 1 - Real.exp (-s_min / 2) := by
          have : Real.exp (-s_min / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          linarith
        exact mul_le_mul htv_lb hf_corr (pow_nonneg h1pos k) (h1pos.trans htv_lb)
  -- Step 2: Combine U m with (U m)ᶜ using finite_parity_test on Bᶜ (and 1 on B \ U m)
  obtain ⟨f_U, hfU_bd, hfU_supp, hfU_corr⟩ := hblocks m le_rfl
  let Q : I → Prop := fun i => i ∈ U m
  let R_pred : {i : I // ¬ Q i} → Prop := fun i => i.1 ∈ B
  obtain ⟨g_c, hgc_bd, hgc_deg, hgc_corr⟩ :=
    hfpt (J := {i : {i : I // ¬ Q i} // ¬ R_pred i})
      (w' := fun i => w i.1.1) (b' := fun i => b i.1.1)
      (fun i => hw i.1.1) (fun i => hb0 i.1.1) (fun i => hb1 i.1.1)
  let h_rest : Cube {i : I // ¬ Q i} → ℝ := fun z =>
    (1 : ℝ) * (walsh Finset.univ (fun i : {i : {i : I // ¬ Q i} // ¬ R_pred i} => z i.1) *
               g_c (fun i => z i.1))
  let ψ : Cube I → ℝ := fun x => f_U (fun i => x i.1) * h_rest (fun i => x i.1)
  have hψ_bd : ∀ x, |ψ x| ≤ 1 := by
    intro x; dsimp only [ψ, h_rest]
    rw [one_mul, abs_mul, abs_mul, abs_walsh, one_mul]
    calc |f_U _| * |g_c _| ≤ 1 * 1 := mul_le_mul (hfU_bd _) (hgc_bd _) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  -- Orthogonality to all characters of cost ≤ totalS w b + z
  have hψ_orth : ∀ J : Finset I, ∑ i ∈ J, w i ≤ totalS w b + z → walshCoeff ψ J = 0 := by
    intro J hJ
    by_contra hne
    dsimp only [ψ] at hne
    rw [walshCoeff_split Q f_U h_rest J] at hne
    have h1ne := left_ne_zero_of_mul hne
    have h2ne := right_ne_zero_of_mul hne
    let J_U : Finset {i : I // Q i} := Finset.univ.filter fun i => i.1 ∈ J
    let J_c : Finset {i : {i : I // ¬ Q i} // ¬ R_pred i} :=
      Finset.univ.filter fun i => i.1.1 ∈ J
    -- 1. Cost on J ∩ U m is ≥ m * δ
    have hcost_U : (m : ℝ) * δ ≤ ∑ i ∈ J.filter Q, w i := by
      have h1ne' : walshCoeff f_U J_U ≠ 0 := by convert h1ne
      have hsub_disj : ∀ r : Fin m, ∃ i ∈ J_U, i.1 ∈ G r :=
        fun r => hfU_supp J_U h1ne' r r.2
      have hge_r : ∀ r : Fin m, δ ≤ ∑ i ∈ J ∩ G r, w i := by
        intro r
        obtain ⟨i, hiU, hiG⟩ := hsub_disj r
        simp only [J_U, Finset.mem_filter, Finset.mem_univ, true_and] at hiU
        have hmem : i.1 ∈ J ∩ G r := Finset.mem_inter.mpr ⟨hiU, hiG⟩
        calc δ ≤ w i.1 := hB_lo i.1 (hGB r hiG)
          _ ≤ ∑ j ∈ J ∩ G r, w j :=
              Finset.single_le_sum (fun j _ => (hw j).le) hmem
      have hsum_bi : ∑ r : Fin m, ∑ i ∈ J ∩ G r, w i =
          ∑ i ∈ Finset.univ.biUnion (fun r : Fin m => J ∩ G r), w i :=
        (Finset.sum_biUnion fun r₁ _ r₂ _ hr =>
          Finset.disjoint_left.mpr fun x hx1 hx2 =>
            Finset.disjoint_left.mp (hGdisj r₁ r₂ hr)
              (Finset.mem_inter.mp hx1).2 (Finset.mem_inter.mp hx2).2).symm
      have hbi_sub : Finset.univ.biUnion (fun r : Fin m => J ∩ G r) ⊆ J.filter Q := by
        refine Finset.biUnion_subset.mpr fun r _ i hi => ?_
        have h' := Finset.mem_inter.mp hi
        exact Finset.mem_filter.mpr ⟨h'.1, Finset.mem_biUnion.mpr ⟨r, by simp, h'.2⟩⟩
      calc (m : ℝ) * δ = ∑ _r : Fin m, δ := by simp
        _ ≤ ∑ r : Fin m, ∑ i ∈ J ∩ G r, w i := Finset.sum_le_sum fun r _ => hge_r r
        _ = ∑ i ∈ Finset.univ.biUnion (fun r : Fin m => J ∩ G r), w i := hsum_bi
        _ ≤ ∑ i ∈ J.filter Q, w i :=
            Finset.sum_le_sum_of_subset_of_nonneg hbi_sub fun i _ _ => (hw i).le
    -- 2. Cost on J ∩ Bᶜ is ≥ totalS (w|_{Bᶜ}) (b|_{Bᶜ}) - A
    have hcost_Bc : totalW (fun i : {i : {i : I // ¬ Q i} // ¬ R_pred i} => w i.1.1) -
        totalR (fun i : {i : {i : I // ¬ Q i} // ¬ R_pred i} => w i.1.1)
               (fun i : {i : {i : I // ¬ Q i} // ¬ R_pred i} => b i.1.1) - A ≤
        ∑ i ∈ J.filter (fun j => j ∉ B), w i := by
      have h2ne' : walshCoeff (fun y : Cube {i : {i : I // ¬ Q i} // ¬ R_pred i} =>
          walsh Finset.univ y * g_c y) J_c ≠ 0 := by
        dsimp only [h_rest] at h2ne
        rw [walshCoeff_split R_pred (fun _ => (1 : ℝ))
          (fun y => walsh Finset.univ y * g_c y)] at h2ne
        have hright := right_ne_zero_of_mul h2ne
        intro h0
        apply hright
        rw [← h0]; congr 1
        ext i; simp [J_c]
      have hcomp_ne : walshCoeff g_c J_cᶜ ≠ 0 := by
        have heq : walshCoeff (fun y => walsh Finset.univ y * g_c y) J_c = walshCoeff g_c J_cᶜ := by
          unfold walshCoeff
          congr 1; ext y
          have h1 : walsh Finset.univ y * g_c y * walsh J_c y =
              g_c y * walsh (symmDiff Finset.univ J_c) y := by
            rw [mul_right_comm (walsh Finset.univ y), walsh_mul, mul_comm]; convert rfl
          have h2 : symmDiff (Finset.univ : Finset {i : {i : I // ¬ Q i} // ¬ R_pred i}) J_c = J_cᶜ := by
            ext i; simp [Finset.mem_symmDiff]
          rw [h1, h2]
        rwa [← heq]
      have hcomp_le : ∑ i ∈ J_cᶜ, w i.1.1 ≤
          totalR (fun i : {i : {i : I // ¬ Q i} // ¬ R_pred i} => w i.1.1)
                 (fun i : {i : {i : I // ¬ Q i} // ¬ R_pred i} => b i.1.1) + A := by
        by_contra hgt
        exact hcomp_ne (hgc_deg J_cᶜ (not_le.mp hgt))
      have htot : ∑ i ∈ J_cᶜ, w i.1.1 + ∑ i ∈ J_c, w i.1.1 =
          totalW (fun i : {i : {i : I // ¬ Q i} // ¬ R_pred i} => w i.1.1) := by
        rw [Finset.sum_compl_add_sum]; rfl
      have hJc_eq_sum : ∑ i ∈ J_c, w i.1.1 = ∑ i ∈ J.filter (fun j => j ∉ B), w i :=
        Finset.sum_nbij (fun i => i.1.1)
          (fun i hi => by
            simp only [J_c, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hi, i.2⟩))
          (fun _ _ _ _ h => Subtype.ext (Subtype.ext h))
          (fun i hi => by
            have h' := Finset.mem_filter.mp (Finset.mem_coe.mp hi)
            have hnQ : ¬ Q i := fun hq => h'.2 (hU_sub m hq)
            exact ⟨⟨⟨i, hnQ⟩, h'.2⟩, by simp [J_c, h'.1], rfl⟩)
          (fun _ _ => rfl)
      linarith
    -- 3. Bound totalS on B by 1 / δ
    have hS_B_le : ∑ i ∈ B, w i * (1 - coordS b i) ≤ 1 / δ := by
      calc ∑ i ∈ B, w i * (1 - coordS b i)
          ≤ ∑ i ∈ B, (1 / δ) * ((w i) ^ 2 * (b i) ^ 2) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have h1ms : 1 - coordS b i ≤ (b i) ^ 2 := by
              have hsq : (coordS b i) ^ 2 = 1 - (b i) ^ 2 := Real.sq_sqrt (by nlinarith [hb0 i, hb1 i])
              have hnn : 0 ≤ coordS b i := Real.sqrt_nonneg _
              nlinarith
            have hwδ : δ ≤ w i := hB_lo i hi
            have h1 : w i ≤ (1 / δ) * (w i) ^ 2 := by
              rw [one_div, inv_mul_eq_div, le_div_iff₀ hδ]; nlinarith [hw i]
            calc w i * (1 - coordS b i) ≤ w i * (b i) ^ 2 :=
                  mul_le_mul_of_nonneg_left h1ms (hw i).le
              _ ≤ ((1 / δ) * (w i) ^ 2) * (b i) ^ 2 :=
                  mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
              _ = (1 / δ) * ((w i) ^ 2 * (b i) ^ 2) := by ring
        _ = (1 / δ) * ∑ i ∈ B, (w i) ^ 2 * (b i) ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ (1 / δ) * ∑ i : I, (w i) ^ 2 * (b i) ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg fun i => by positivity) (by positivity)
        _ = 1 / δ := by rw [hV, mul_one]
    have hS_split : totalS w b =
        (∑ i ∈ B, w i * (1 - coordS b i)) +
        (totalW (fun i : {i : {i : I // ¬ Q i} // ¬ R_pred i} => w i.1.1) -
         totalR (fun i : {i : {i : I // ¬ Q i} // ¬ R_pred i} => w i.1.1)
                (fun i : {i : {i : I // ¬ Q i} // ¬ R_pred i} => b i.1.1)) := by
      have hBc_sum : totalW (fun i : {i : {i : I // ¬ Q i} // ¬ R_pred i} => w i.1.1) -
          totalR (fun i : {i : {i : I // ¬ Q i} // ¬ R_pred i} => w i.1.1)
                 (fun i : {i : {i : I // ¬ Q i} // ¬ R_pred i} => b i.1.1) =
          ∑ i ∈ Finset.univ.filter (fun j : I => j ∉ B), w i * (1 - coordS b i) := by
        unfold totalW totalR
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_nbij (fun i => i.1.1)
          (fun i _ => Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩))
          (fun _ _ _ _ h => Subtype.ext (Subtype.ext h))
          (fun i hi => by
            have h' := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
            exact ⟨⟨⟨i, fun hq => h' (hU_sub m hq)⟩, h'⟩, Finset.mem_univ _, rfl⟩)
          (fun i _ => by dsimp only [coordS]; ring)
      rw [hBc_sum]
      unfold totalS totalW totalR
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ i : I, w i - w i * coordS b i = w i * (1 - coordS b i) := fun i => by ring
      simp_rw [hterm]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : I => j ∈ B)]
      congr 1; simp
    -- 4. Disjointness of J ∩ U m and J ∩ Bᶜ gives ∑_{J} w ≥ ∑_{J∩U} w + ∑_{J∩Bᶜ} w > totalS + z
    have hJ_ge : ∑ i ∈ J.filter Q, w i + ∑ i ∈ J.filter (fun j => j ∉ B), w i ≤ ∑ i ∈ J, w i := by
      have hdisj : Disjoint (J.filter Q) (J.filter (fun j => j ∉ B)) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        exact (Finset.mem_filter.mp hi2).2 (hU_sub m (Finset.mem_filter.mp hi1).2)
      rw [← Finset.sum_union hdisj]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        (fun i _ _ => (hw i).le)
    dsimp only [z] at hJ
    linarith
  -- Step 3: Evaluate correlation unifAvg (prodDensity b * ψ) via two splits
  have hcorr_eq : unifAvg (fun x => prodDensity b x * ψ x) =
      unifAvg (fun y : Cube {i : I // Q i} => prodDensity (fun i : {i : I // Q i} => b i.1) y * f_U y) *
      unifAvg (fun y : Cube {i : {i : I // ¬ Q i} // ¬ R_pred i} =>
        prodDensity (fun i : {i : {i : I // ¬ Q i} // ¬ R_pred i} => b i.1.1) y * walsh Finset.univ y * g_c y) := by
    have h1 : (fun x : Cube I => prodDensity b x * ψ x) =
        fun x => (prodDensity (fun i : {i : I // Q i} => b i.1) (fun i => x i.1) * f_U (fun i => x i.1)) *
                 (prodDensity (fun i : {i : I // ¬ Q i} => b i.1) (fun i => x i.1) * h_rest (fun i => x i.1)) := by
      ext x; rw [prodDensity_split Q]; dsimp only [ψ]
      rw [mul_assoc, mul_left_comm (prodDensity (fun i : {i : I // ¬ Q i} => b i.1) _), ← mul_assoc]
      convert rfl
    rw [h1, unifAvg_split Q
      (fun y => prodDensity (fun i : {i : I // Q i} => b i.1) y * f_U y)
      (fun z => prodDensity (fun i : {i : I // ¬ Q i} => b i.1) z * h_rest z)]
    refine congrArg₂ (· * ·) (by convert rfl) ?_
    have h2 : (fun z : Cube {i : I // ¬ Q i} =>
        prodDensity (fun i : {i : I // ¬ Q i} => b i.1) z * h_rest z) =
        fun z =>
          (prodDensity (fun i : {i : {i : I // ¬ Q i} // R_pred i} => b i.1.1) (fun i => z i.1) * 1) *
          (prodDensity (fun i : {i : {i : I // ¬ Q i} // ¬ R_pred i} => b i.1.1) (fun i => z i.1) *
            walsh Finset.univ (fun i : {i : {i : I // ¬ Q i} // ¬ R_pred i} => z i.1) *
            g_c (fun i : {i : {i : I // ¬ Q i} // ¬ R_pred i} => z i.1)) := by
      ext z; rw [prodDensity_split R_pred]; dsimp only [h_rest]; ring
    rw [h2, unifAvg_split R_pred
      (fun y => prodDensity (fun i : {i : {i : I // ¬ Q i} // R_pred i} => b i.1.1) y * 1)
      (fun y => prodDensity (fun i : {i : {i : I // ¬ Q i} // ¬ R_pred i} => b i.1.1) y *
        walsh Finset.univ y * g_c y)]
    simp_rw [mul_one, unifAvg_prodDensity, one_mul]
  have hgc_lb : (7 / 8 : ℝ) ≤
      unifAvg (fun y : Cube {i : {i : I // ¬ Q i} // ¬ R_pred i} =>
        prodDensity (fun i : {i : {i : I // ¬ Q i} // ¬ R_pred i} => b i.1.1) y * walsh Finset.univ y * g_c y) := by
    have hV_sub : ∑ i : {i : {i : I // ¬ Q i} // ¬ R_pred i}, (w i.1.1) ^ 2 * (b i.1.1) ^ 2 ≤ 1 := by
      rw [← hV]
      have heq : ∑ i : {i : {i : I // ¬ Q i} // ¬ R_pred i}, (w i.1.1) ^ 2 * (b i.1.1) ^ 2 =
          ∑ i ∈ Finset.univ.filter (fun j : I => j ∉ B), (w i) ^ 2 * (b i) ^ 2 :=
        Finset.sum_nbij (fun i => i.1.1)
          (fun i _ => Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩))
          (fun _ _ _ _ h => Subtype.ext (Subtype.ext h))
          (fun i hi => by
            have h' := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
            exact ⟨⟨⟨i, fun hq => h' (hU_sub m hq)⟩, h'⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      rw [heq]
      exact Finset.sum_le_univ_sum_of_nonneg fun i => by positivity
    have h1 : C_kern * (∑ i : {i : {i : I // ¬ Q i} // ¬ R_pred i}, (w i.1.1) ^ 2 * (b i.1.1) ^ 2) /
        (2 * A ^ 2) ≤ 1 / 8 :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hV_sub hCk.le) (by positivity)).trans
        (by rw [mul_one]; exact hA2)
    have hgc_corr' : 1 - C_kern * (∑ i : {i : {i : I // ¬ Q i} // ¬ R_pred i}, (w i.1.1) ^ 2 * (b i.1.1) ^ 2) /
        (2 * A ^ 2) ≤
        unifAvg (fun y : Cube {i : {i : I // ¬ Q i} // ¬ R_pred i} =>
          prodDensity (fun i : {i : {i : I // ¬ Q i} // ¬ R_pred i} => b i.1.1) y * walsh Finset.univ y * g_c y) := by
      convert hgc_corr
    linarith only [hgc_corr', h1]
  have h1pos : 0 ≤ 1 - Real.exp (-s_min / 2) := by
    have : Real.exp (-s_min / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hcorr_lb : (7 / 8 : ℝ) * (1 - Real.exp (-s_min / 2)) ^ m ≤ unifAvg (fun x => prodDensity b x * ψ x) := by
    rw [hcorr_eq, mul_comm (7 / 8 : ℝ)]
    exact mul_le_mul hfU_corr hgc_lb (by norm_num) ((pow_nonneg h1pos m).trans hfU_corr)
  exact (hcorr_lb.trans (approxError_ge_of_test hdz hψ_bd hψ_orth)).trans (approxError_unconstrained_le hdz)

/-- Case 2 tensorization upper bound: given a partition of `I` into `A₁` (dropped to `1`),
`A₂` (kept exact, with `R(A₂) ≤ η x`), and `A₃` (approximated by `smoothing_estimate` with
`V = 1 - v` and `H = c / x`), we obtain a probability density of degree `≤ S + x` with
`ℓ₁` error at most `√(exp(∑_{A₁} b_i²) - 1) + C exp((-1 + (1-v)/2 + 3 η) x²)`. -/
private lemma three_part_upper_bound {I : Type} [Fintype I]
    {w b : I → ℝ} (hw : ∀ i, 0 < w i) (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, b i ≤ 1)
    {η c C v x : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 8) (hc : 0 < c) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hx2 : 2 ≤ x)
    (hsmooth : ∀ {J : Type} [Fintype J] (w' b' : J → ℝ),
      (∀ i, 0 < w' i) → (∀ i, 0 ≤ b' i) → (∀ i, b' i < 1) →
      ∀ {V H x' : ℝ}, 0 ≤ V → V ≤ 1 → 0 ≤ H →
        (∑ i : J, (w' i) ^ 2 * (b' i) ^ 2 ≤ V) →
        (∀ i, w' i ≤ H * coordS b' i) →
        2 ≤ x' → x' * H ≤ c →
        approxError .prob w' b' (totalS w' b' + (1 - η) * x') ≤
          C * Real.exp ((-1 + V / 2 + 3 * η) * x' ^ 2))
    (hA2_R : ∑ i ∈ Finset.univ.filter (fun i : I => w i < c / (2 * x) ∧ (c / x) * coordS b i < w i),
      w i * coordS b i ≤ η * x)
    (hA3_V : ∑ i ∈ Finset.univ.filter (fun i : I => w i < c / (2 * x) ∧ w i ≤ (c / x) * coordS b i),
      (w i) ^ 2 * (b i) ^ 2 ≤ 1 - v)
    (conv : Convention) :
    approxError conv w b (totalS w b + x) ≤
      Real.sqrt (Real.exp (∑ i ∈ Finset.univ.filter (fun i : I => c / (2 * x) ≤ w i), (b i) ^ 2) - 1) +
        C * Real.exp ((-1 + (1 - v) / 2 + 3 * η) * x ^ 2) := by
  classical
  have hx_pos : 0 < x := by linarith
  have hS_nonneg : 0 ≤ totalS w b := by
    unfold totalS totalW totalR; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun i _ => ?_
    have hs1 : coordS b i ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [hb0 i])
    nlinarith [hw i]
  have hd_nonneg : 0 ≤ totalS w b + x := by linarith
  let P₁ : I → Prop := fun i => c / (2 * x) ≤ w i
  let P₂ : {i : I // ¬ P₁ i} → Prop := fun i => (c / x) * coordS b i.1 < w i.1
  let I₃ : Type := {i : {i : I // ¬ P₁ i} // ¬ P₂ i}
  have hI₃_H : ∀ i : I₃, w i.1.1 ≤ (c / x) * coordS (fun j : I₃ => b j.1.1) i :=
    fun i => not_lt.mp i.2
  have hI₃_b1 : ∀ i : I₃, b i.1.1 < 1 := by
    intro i
    have hle := hI₃_H i
    have hs_pos : 0 < coordS (fun j : I₃ => b j.1.1) i := by
      by_contra h0
      have hsq0 : coordS (fun j : I₃ => b j.1.1) i = 0 := le_antisymm (not_lt.mp h0) (Real.sqrt_nonneg _)
      rw [hsq0, mul_zero] at hle; linarith [hw i.1.1]
    have h1 : 0 < 1 - (b i.1.1) ^ 2 := by
      by_contra h; exact absurd (Real.sqrt_eq_zero_of_nonpos (not_lt.mp h)) hs_pos.ne'
    nlinarith [hb0 i.1.1]
  have hI₃_V : ∑ i : I₃, (w i.1.1) ^ 2 * (b i.1.1) ^ 2 ≤ 1 - v := by
    have heq : ∑ i : I₃, (w i.1.1) ^ 2 * (b i.1.1) ^ 2 =
        ∑ i ∈ Finset.univ.filter (fun i : I => w i < c / (2 * x) ∧ w i ≤ (c / x) * coordS b i),
          (w i) ^ 2 * (b i) ^ 2 :=
      Finset.sum_nbij (fun i => i.1.1)
        (fun i _ => Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ⟨not_le.mp i.1.2, not_lt.mp i.2⟩⟩))
        (fun _ _ _ _ h => Subtype.ext (Subtype.ext h))
        (fun i hi => by
          have h' := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
          exact ⟨⟨⟨i, not_le.mpr h'.1⟩, not_lt.mpr h'.2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [heq]; exact hA3_V
  have hsm := hsmooth (fun i : I₃ => w i.1.1) (fun i : I₃ => b i.1.1)
    (fun i => hw i.1.1) (fun i => hb0 i.1.1) hI₃_b1
    (V := 1 - v) (H := c / x) (x' := x)
    (by linarith) (by linarith) (by positivity) hI₃_V hI₃_H hx2
    (by rw [mul_div_cancel₀ _ hx_pos.ne'])
  -- For any ε > 0, pick feasible ν₃ with error ≤ approxError + ε, then let ε → 0
  suffices hε : ∀ ε > 0, approxError conv w b (totalS w b + x) ≤
      Real.sqrt (Real.exp (∑ i ∈ Finset.univ.filter (fun i : I => c / (2 * x) ≤ w i), (b i) ^ 2) - 1) +
        C * Real.exp ((-1 + (1 - v) / 2 + 3 * η) * x ^ 2) + ε by
    by_contra hgt
    have hpos : 0 < approxError conv w b (totalS w b + x) -
        (Real.sqrt (Real.exp (∑ i ∈ Finset.univ.filter (fun i : I => c / (2 * x) ≤ w i), (b i) ^ 2) - 1) +
          C * Real.exp ((-1 + (1 - v) / 2 + 3 * η) * x ^ 2)) := by linarith
    have := hε _ (half_pos hpos)
    linarith
  intro ε hε
  have hS₃_nn : 0 ≤ totalS (fun i : I₃ => w i.1.1) (fun i : I₃ => b i.1.1) + (1 - η) * x := by
    have hS₃ : 0 ≤ totalS (fun i : I₃ => w i.1.1) (fun i : I₃ => b i.1.1) := by
      unfold totalS totalW totalR; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_nonneg fun i _ => ?_
      have hs1 : coordS (fun j : I₃ => b j.1.1) i ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [hb0 i.1.1])
      nlinarith [hw i.1.1]
    nlinarith
  have hne₃ : { e : ℝ | ∃ f : Cube I₃ → ℝ,
      Feasible .prob (fun i : I₃ => w i.1.1) (totalS (fun i : I₃ => w i.1.1) (fun i : I₃ => b i.1.1) + (1 - η) * x) f ∧
      e = unifAvg (fun z => |f z - prodDensity (fun i : I₃ => b i.1.1) z|) }.Nonempty :=
    ⟨_, fun _ => 1, ⟨hasWeightedDeg_const hS₃_nn 1, fun _ => zero_le_one, unifAvg_const 1⟩, rfl⟩
  obtain ⟨e₃, ⟨ν₃, hν₃_feas, rfl⟩, he₃_lt⟩ :=
    Real.lt_sInf_add_pos hne₃ hε
  -- Define tensorized probability density f = 1_{A₁} * μ_{A₂} * ν₃
  let f₂₃ : Cube {i : I // ¬ P₁ i} → ℝ := fun z =>
    prodDensity (fun i : {i : {i : I // ¬ P₁ i} // P₂ i} => b i.1.1) (fun i => z i.1) *
    ν₃ (fun i => z i.1)
  let f : Cube I → ℝ := fun x => 1 * f₂₃ (fun i => x i.1)
  have hb_abs : ∀ i, |b i| ≤ 1 := fun i => by rw [abs_of_nonneg (hb0 i)]; exact hb1 i
  have hf_prob : Feasible .prob w (totalS w b + x) f := by
    refine ⟨?_, fun y => ?_, ?_⟩
    · -- Weighted degree ≤ totalS w b + x
      intro J hJ
      dsimp only [f]
      rw [walshCoeff_split P₁ (fun _ => (1 : ℝ)) f₂₃ J]
      let J₁ : Finset {i : I // P₁ i} := Finset.univ.filter fun i => i.1 ∈ J
      by_cases hJ₁ : J₁ = ∅
      · dsimp only [f₂₃]
        rw [walshCoeff_split P₂ _ ν₃]
        let J₂ : Finset {i : {i : I // ¬ P₁ i} // P₂ i} :=
          Finset.univ.filter fun i => i.1 ∈ Finset.univ.filter fun j : {j : I // ¬ P₁ j} => j.1 ∈ J
        let J₃ : Finset I₃ :=
          Finset.univ.filter fun i => i.1 ∈ Finset.univ.filter fun j : {j : I // ¬ P₁ j} => j.1 ∈ J
        have hJ₃_gt : totalS (fun i : I₃ => w i.1.1) (fun i : I₃ => b i.1.1) + (1 - η) * x <
            ∑ i ∈ J₃, w i.1.1 := by
          -- ∑_{J} w = ∑_{J₂} w + ∑_{J₃} w (since J₁ = ∅)
          have hJ_split : ∑ i ∈ J, w i = ∑ i ∈ J₂, w i.1.1 + ∑ i ∈ J₃, w i.1.1 := by
            have hJ_noP₁ : ∀ i ∈ J, ¬ P₁ i := by
              intro i hi hP₁
              have : (⟨i, hP₁⟩ : {j : I // P₁ j}) ∈ J₁ := by simp [J₁, hi]
              rw [hJ₁] at this; exact Finset.notMem_empty _ this
            rw [← Finset.sum_filter_add_sum_filter_not J (fun i => (c / x) * coordS b i < w i)]
            congr 1
            · symm
              refine Finset.sum_nbij (fun i => i.1.1)
                (fun i hi => by
                  simp only [J₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi
                  exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hi, i.2⟩))
                (fun _ _ _ _ h => Subtype.ext (Subtype.ext h))
                (fun i hi => by
                  have h' := Finset.mem_filter.mp (Finset.mem_coe.mp hi)
                  exact ⟨⟨⟨i, hJ_noP₁ i h'.1⟩, h'.2⟩, by simp [J₂, h'.1], rfl⟩)
                (fun _ _ => rfl)
            · symm
              refine Finset.sum_nbij (fun i => i.1.1)
                (fun i hi => by
                  simp only [J₃, Finset.mem_filter, Finset.mem_univ, true_and] at hi
                  exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hi, i.2⟩))
                (fun _ _ _ _ h => Subtype.ext (Subtype.ext h))
                (fun i hi => by
                  have h' := Finset.mem_filter.mp (Finset.mem_coe.mp hi)
                  exact ⟨⟨⟨i, hJ_noP₁ i h'.1⟩, h'.2⟩, by simp [J₃, h'.1], rfl⟩)
                (fun _ _ => rfl)
          have hJ₂_le : ∑ i ∈ J₂, w i.1.1 ≤
              totalS (fun i : {i : {i : I // ¬ P₁ i} // P₂ i} => w i.1.1)
                     (fun i : {i : {i : I // ¬ P₁ i} // P₂ i} => b i.1.1) + η * x := by
            have h1 : ∑ i ∈ J₂, w i.1.1 ≤ ∑ i : {i : {i : I // ¬ P₁ i} // P₂ i}, w i.1.1 :=
              Finset.sum_le_univ_sum_of_nonneg fun i => (hw i.1.1).le
            have hR₂ : totalR (fun i : {i : {i : I // ¬ P₁ i} // P₂ i} => w i.1.1)
                              (fun i : {i : {i : I // ¬ P₁ i} // P₂ i} => b i.1.1) ≤ η * x := by
              unfold totalR
              have heq : ∑ i : {i : {i : I // ¬ P₁ i} // P₂ i}, w i.1.1 * coordS (fun j => b j.1.1) i =
                  ∑ i ∈ Finset.univ.filter (fun i : I => w i < c / (2 * x) ∧ (c / x) * coordS b i < w i),
                    w i * coordS b i :=
                Finset.sum_nbij (fun i => i.1.1)
                  (fun i _ => Finset.mem_coe.mpr (Finset.mem_filter.mpr
                    ⟨Finset.mem_univ _, ⟨not_le.mp i.1.2, i.2⟩⟩))
                  (fun _ _ _ _ h => Subtype.ext (Subtype.ext h))
                  (fun i hi => by
                    have h' := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
                    exact ⟨⟨⟨i, not_le.mpr h'.1⟩, h'.2⟩, Finset.mem_univ _, rfl⟩)
                  (fun _ _ => rfl)
              rw [heq]; exact hA2_R
            unfold totalS totalW totalR; unfold totalR at hR₂; linarith
          have hS_ge : totalS (fun i : {i : {i : I // ¬ P₁ i} // P₂ i} => w i.1.1)
                              (fun i : {i : {i : I // ¬ P₁ i} // P₂ i} => b i.1.1) +
              totalS (fun i : I₃ => w i.1.1) (fun i : I₃ => b i.1.1) ≤ totalS w b := by
            have h23 : totalS (fun i : {i : {i : I // ¬ P₁ i} // P₂ i} => w i.1.1)
                              (fun i : {i : {i : I // ¬ P₁ i} // P₂ i} => b i.1.1) +
                totalS (fun i : I₃ => w i.1.1) (fun i : I₃ => b i.1.1) =
                ∑ i ∈ Finset.univ.filter (fun j : I => ¬ P₁ j), w i * (1 - coordS b i) := by
              unfold totalS totalW totalR
              rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
              have hA₂_eq : ∑ i : {i : {i : I // ¬ P₁ i} // P₂ i}, (w i.1.1 - w i.1.1 * coordS (fun j => b j.1.1) i) =
                  ∑ i ∈ (Finset.univ.filter fun j : I => ¬ P₁ j).filter (fun j => (c / x) * coordS b j < w j),
                    w i * (1 - coordS b i) :=
                Finset.sum_nbij (fun i => i.1.1)
                  (fun i _ => Finset.mem_coe.mpr (Finset.mem_filter.mpr
                    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.1.2⟩, i.2⟩))
                  (fun _ _ _ _ h => Subtype.ext (Subtype.ext h))
                  (fun i hi => by
                    have h' := Finset.mem_filter.mp (Finset.mem_coe.mp hi)
                    exact ⟨⟨⟨i, (Finset.mem_filter.mp h'.1).2⟩, h'.2⟩, Finset.mem_univ _, rfl⟩)
                  (fun i _ => by dsimp only [coordS]; ring)
              have hA₃_eq : ∑ i : I₃, (w i.1.1 - w i.1.1 * coordS (fun j => b j.1.1) i) =
                  ∑ i ∈ (Finset.univ.filter fun j : I => ¬ P₁ j).filter (fun j => ¬ (c / x) * coordS b j < w j),
                    w i * (1 - coordS b i) :=
                Finset.sum_nbij (fun i => i.1.1)
                  (fun i _ => Finset.mem_coe.mpr (Finset.mem_filter.mpr
                    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.1.2⟩, i.2⟩))
                  (fun _ _ _ _ h => Subtype.ext (Subtype.ext h))
                  (fun i hi => by
                    have h' := Finset.mem_filter.mp (Finset.mem_coe.mp hi)
                    exact ⟨⟨⟨i, (Finset.mem_filter.mp h'.1).2⟩, h'.2⟩, Finset.mem_univ _, rfl⟩)
                  (fun i _ => by dsimp only [coordS]; ring)
              rw [hA₂_eq, hA₃_eq, Finset.sum_filter_add_sum_filter_not]
            rw [h23]
            unfold totalS totalW totalR; rw [← Finset.sum_sub_distrib]
            have hterm : ∀ i : I, w i - w i * coordS b i = w i * (1 - coordS b i) := fun i => by ring
            simp_rw [hterm]
            exact Finset.sum_le_univ_sum_of_nonneg fun i => by
              have hs1 : coordS b i ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [hb0 i])
              nlinarith [hw i]
          linarith
        exact mul_eq_zero.mpr (Or.inr (mul_eq_zero.mpr (Or.inr (by convert hν₃_feas.1 J₃ hJ₃_gt))))
      · have h0 : walshCoeff (fun _ : Cube {i : I // P₁ i} => (1 : ℝ)) J₁ = 0 := by
          unfold walshCoeff; simp_rw [one_mul]; rw [unifAvg_walsh, ite_eq_right hJ₁]
        exact mul_eq_zero.mpr (Or.inl (by convert h0))
    · -- Nonnegativity
      dsimp only [f, f₂₃]
      exact mul_nonneg zero_le_one (mul_nonneg
        (prodDensity_nonneg (fun i : {i : {i : I // ¬ P₁ i} // P₂ i} => hb_abs i.1.1) _) (hν₃_feas.2.1 _))
    · -- Mass one
      dsimp only [f]
      rw [unifAvg_split P₁ (fun _ => (1 : ℝ)) f₂₃, unifAvg_const, one_mul]
      dsimp only [f₂₃]
      rw [unifAvg_split P₂ (prodDensity (fun i : {i : {i : I // ¬ P₁ i} // P₂ i} => b i.1.1)) ν₃,
        unifAvg_prodDensity, hν₃_feas.2.2, one_mul]
  -- Bound ℓ₁ error of f vs prodDensity b
  have herr_f : unifAvg (fun y => |f y - prodDensity b y|) ≤
      Real.sqrt (Real.exp (∑ i ∈ Finset.univ.filter (fun i : I => c / (2 * x) ≤ w i), (b i) ^ 2) - 1) +
        unifAvg (fun z => |ν₃ z - prodDensity (fun i : I₃ => b i.1.1) z|) := by
    have hpt : ∀ y : Cube I, |f y - prodDensity b y| ≤
        |1 - prodDensity (fun i : {i : I // P₁ i} => b i.1) (fun i => y i.1)| * f₂₃ (fun i => y i.1) +
        prodDensity (fun i : {i : I // P₁ i} => b i.1) (fun i => y i.1) *
          (prodDensity (fun i : {i : {i : I // ¬ P₁ i} // P₂ i} => b i.1.1) (fun i => y i.1.1) *
            |ν₃ (fun i => y i.1.1) - prodDensity (fun i : I₃ => b i.1.1) (fun i => y i.1.1)|) := by
      intro y
      have hsplit : f y - prodDensity b y =
          (1 - prodDensity (fun i : {i : I // P₁ i} => b i.1) (fun i => y i.1)) * f₂₃ (fun i => y i.1) +
          prodDensity (fun i : {i : I // P₁ i} => b i.1) (fun i => y i.1) *
            (prodDensity (fun i : {i : {i : I // ¬ P₁ i} // P₂ i} => b i.1.1) (fun i => y i.1.1) *
              (ν₃ (fun i => y i.1.1) - prodDensity (fun i : I₃ => b i.1.1) (fun i => y i.1.1))) := by
        rw [prodDensity_split P₁ b y, prodDensity_split P₂ (fun i : {i : I // ¬ P₁ i} => b i.1) (fun i => y i.1)]
        dsimp only [f, f₂₃]; ring
      rw [hsplit]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        have hf23_nn : 0 ≤ f₂₃ (fun i => y i.1) :=
          mul_nonneg (prodDensity_nonneg (fun i : {i : {i : I // ¬ P₁ i} // P₂ i} => hb_abs i.1.1) _) (hν₃_feas.2.1 _)
        rw [abs_of_nonneg hf23_nn]
      · rw [abs_mul, abs_mul,
          abs_of_nonneg (prodDensity_nonneg (fun i : {i : I // P₁ i} => hb_abs i.1) _),
          abs_of_nonneg (prodDensity_nonneg (fun i : {i : {i : I // ¬ P₁ i} // P₂ i} => hb_abs i.1.1) _)]
    calc unifAvg (fun y => |f y - prodDensity b y|)
        ≤ unifAvg (fun y =>
            |1 - prodDensity (fun i : {i : I // P₁ i} => b i.1) (fun i => y i.1)| * f₂₃ (fun i => y i.1)) +
          unifAvg (fun y =>
            prodDensity (fun i : {i : I // P₁ i} => b i.1) (fun i => y i.1) *
              (prodDensity (fun i : {i : {i : I // ¬ P₁ i} // P₂ i} => b i.1.1) (fun i => y i.1.1) *
                |ν₃ (fun i => y i.1.1) - prodDensity (fun i : I₃ => b i.1.1) (fun i => y i.1.1)|)) := by
          rw [← unifAvg_add]; exact unifAvg_mono hpt
      _ = unifAvg (fun z : Cube {i : I // P₁ i} => |1 - prodDensity (fun i : {i : I // P₁ i} => b i.1) z|) * 1 +
          1 * (1 * unifAvg (fun z : Cube I₃ => |ν₃ z - prodDensity (fun i : I₃ => b i.1.1) z|)) := by
          rw [unifAvg_split P₁ (fun z => |1 - prodDensity (fun i : {i : I // P₁ i} => b i.1) z|) f₂₃,
            unifAvg_split P₁ (prodDensity (fun i : {i : I // P₁ i} => b i.1))
              (fun z => prodDensity (fun i : {i : {i : I // ¬ P₁ i} // P₂ i} => b i.1.1) (fun i => z i.1) *
                |ν₃ (fun i => z i.1) - prodDensity (fun i : I₃ => b i.1.1) (fun i => z i.1)|),
            unifAvg_prodDensity]
          have hf23_one : unifAvg f₂₃ = 1 := by
            dsimp only [f₂₃]
            rw [unifAvg_split P₂ (prodDensity (fun i : {i : {i : I // ¬ P₁ i} // P₂ i} => b i.1.1)) ν₃,
              unifAvg_prodDensity, hν₃_feas.2.2, one_mul]
          rw [hf23_one,
            unifAvg_split P₂ (prodDensity (fun i : {i : {i : I // ¬ P₁ i} // P₂ i} => b i.1.1))
              (fun z => |ν₃ z - prodDensity (fun i : I₃ => b i.1.1) z|),
            unifAvg_prodDensity]
      _ ≤ Real.sqrt (Real.exp (∑ i ∈ Finset.univ.filter (fun i : I => c / (2 * x) ≤ w i), (b i) ^ 2) - 1) +
            unifAvg (fun z => |ν₃ z - prodDensity (fun i : I₃ => b i.1.1) z|) := by
          rw [mul_one, one_mul, one_mul]
          refine add_le_add ?_ le_rfl
          have hsum_eq : ∑ i : {i : I // P₁ i}, (b i.1) ^ 2 =
              ∑ i ∈ Finset.univ.filter (fun i : I => c / (2 * x) ≤ w i), (b i) ^ 2 :=
            Finset.sum_nbij Subtype.val
              (fun i _ => Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩))
              (fun _ _ _ _ h => Subtype.ext h)
              (fun i hi => ⟨⟨i, (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2⟩, Finset.mem_univ _, rfl⟩)
              (fun _ _ => rfl)
          rw [← hsum_eq]
          exact l1_const_one_prodDensity_le (fun i : {i : I // P₁ i} => b i.1)
  have he₃_lt' : unifAvg (fun z => |ν₃ z - prodDensity (fun i : I₃ => b i.1.1) z|) <
      approxError .prob (fun i : I₃ => w i.1.1) (fun i : I₃ => b i.1.1)
        (totalS (fun i : I₃ => w i.1.1) (fun i : I₃ => b i.1.1) + (1 - η) * x) + ε := he₃_lt
  calc approxError conv w b (totalS w b + x)
      ≤ approxError .prob w b (totalS w b + x) := approxError_le_prob hd_nonneg
    _ ≤ unifAvg (fun y => |f y - prodDensity b y|) := approxError_le_of_feasible hf_prob
    _ ≤ Real.sqrt (Real.exp (∑ i ∈ Finset.univ.filter (fun i : I => c / (2 * x) ≤ w i), (b i) ^ 2) - 1) +
          unifAvg (fun z => |ν₃ z - prodDensity (fun i : I₃ => b i.1.1) z|) := herr_f
    _ ≤ Real.sqrt (Real.exp (∑ i ∈ Finset.univ.filter (fun i : I => c / (2 * x) ≤ w i), (b i) ^ 2) - 1) +
          C * Real.exp ((-1 + (1 - v) / 2 + 3 * η) * x ^ 2) + ε := by linarith [hsm, he₃_lt']

set_option maxHeartbeats 600000 in
/-- **Converse under infinitesimality** (`main.tex`, Section `sec:law`, "Converse and moderate
deviations"): assume `max_i h_i |b_i| → 0`. If for any one of the four conventions,
`E(S + z T) → limitFactor conv * Φ(-z)` at every fixed `z : ℝ`, then the Lindeberg-type
condition `eq:lawL` holds: for every `δ > 0`, `∑_{h_i > δ s_i} h_i² b_i² → 0`. -/
theorem converse_under_infinitesimality
    {I : ℕ → Type} [∀ n, Fintype (I n)]
    (w b : ∀ n, I n → ℝ)
    (hw : ∀ n i, 0 < w n i)
    (hb : ∀ n i, |b n i| ≤ 1)
    (hT : ∀ n, 0 < totalT (w n) (b n))
    (hinf : ∀ ε > 0, ∀ᶠ n in atTop, ∀ i : I n, normWeight (w n) (b n) i * |b n i| ≤ ε)
    (conv : Convention)
    (hconv : ∀ z : ℝ, Tendsto
      (fun n => approxError conv (w n) (b n) (totalS (w n) (b n) + z * totalT (w n) (b n)))
      atTop (nhds (limitFactor conv * stdGaussianCDF (-z)))) :
    ∀ δ > 0, Tendsto
      (fun n => ∑ i ∈ Finset.univ.filter (fun i : I n => δ * coordS (b n) i < normWeight (w n) (b n) i),
        (normWeight (w n) (b n) i) ^ 2 * (b n i) ^ 2)
      atTop (nhds 0) := by
  classical
  -- Scale-and-reflect identity for each n and z
  have hscale_eq : ∀ n z,
      approxError conv (w n) (b n) (totalS (w n) (b n) + z * totalT (w n) (b n)) =
      approxError conv (normWeight (w n) (b n)) (fun i => |b n i|)
        (totalS (normWeight (w n) (b n)) (fun i => |b n i|) + z) := by
    intro n z
    have hTpos := hT n
    have h1 := approxError_scale conv (w := w n) (b := b n)
      (d := totalS (w n) (b n) + z * totalT (w n) (b n)) (c := (totalT (w n) (b n))⁻¹)
      (inv_pos.mpr hTpos)
    have hw_eq : (fun i => (totalT (w n) (b n))⁻¹ * w n i) = normWeight (w n) (b n) := by
      ext i; unfold normWeight; ring
    have hs_eq : ∀ i, coordS (fun j => |b n j|) i = coordS (b n) i := fun i => by
      unfold coordS; simp [sq_abs]
    have hd_eq : (totalT (w n) (b n))⁻¹ * (totalS (w n) (b n) + z * totalT (w n) (b n)) =
        totalS (normWeight (w n) (b n)) (fun i => |b n i|) + z := by
      unfold totalS totalW totalR normWeight
      simp_rw [hs_eq]
      rw [mul_add, mul_sub, Finset.mul_sum, Finset.mul_sum]
      have h1' : (totalT (w n) (b n))⁻¹ * (z * totalT (w n) (b n)) = z := by field_simp [hTpos.ne']
      rw [h1']; congr 1; congr 1
      · refine Finset.sum_congr rfl fun i _ => by ring
      · refine Finset.sum_congr rfl fun i _ => by ring
    rw [← h1, hw_eq, hd_eq, approxError_abs_bias]
  have hV_eq : ∀ n, ∑ i : I n, (normWeight (w n) (b n) i) ^ 2 * |b n i| ^ 2 = 1 := by
    intro n
    have hTpos := hT n
    have hTsq : (totalT (w n) (b n)) ^ 2 = ∑ i : I n, (w n i) ^ 2 * (b n i) ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun i _ => by positivity)
    unfold normWeight
    simp_rw [div_pow, sq_abs, div_mul_eq_mul_div, ← Finset.sum_div, ← hTsq]
    exact div_self (pow_ne_zero 2 hTpos.ne')
  -- Proof by contradiction
  intro δ₀ hδ₀
  by_contra hnot
  -- Extract v > 0 and subsequence φ along which tail variance ≥ v
  rw [Metric.tendsto_atTop] at hnot
  have hex_v : ∃ v > 0, ∀ N : ℕ, ∃ n ≥ N,
      v ≤ ∑ i ∈ Finset.univ.filter (fun i : I n => δ₀ * coordS (b n) i < normWeight (w n) (b n) i),
        (normWeight (w n) (b n) i) ^ 2 * (b n i) ^ 2 := by
    by_contra hall
    apply hnot
    intro ε hε
    have hno : ¬ ∀ N : ℕ, ∃ n ≥ N,
        ε ≤ ∑ i ∈ Finset.univ.filter (fun i : I n => δ₀ * coordS (b n) i < normWeight (w n) (b n) i),
          (normWeight (w n) (b n) i) ^ 2 * (b n i) ^ 2 := fun h => hall ⟨ε, hε, h⟩
    have hexN : ∃ N : ℕ, ∀ n ≥ N,
        ∑ i ∈ Finset.univ.filter (fun i : I n => δ₀ * coordS (b n) i < normWeight (w n) (b n) i),
          (normWeight (w n) (b n) i) ^ 2 * (b n i) ^ 2 < ε := by
      by_contra h
      apply hno; intro N
      by_contra h2
      exact h ⟨N, fun n hn => by by_contra hge; exact h2 ⟨n, hn, not_lt.mp hge⟩⟩
    obtain ⟨N, hN⟩ := hexN
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun i _ => by positivity)]
    exact hN n hn
  obtain ⟨v, hv_pos, hv_freq⟩ := hex_v
  obtain ⟨φ, hφ_mono, hφ_v⟩ := subseq_of_frequently hv_freq
  have hv_le1 : v ≤ 1 := by
    have h1 := hφ_v 0
    have h2 : ∑ i ∈ Finset.univ.filter (fun i : I (φ 0) => δ₀ * coordS (b (φ 0)) i < normWeight (w (φ 0)) (b (φ 0)) i),
        (normWeight (w (φ 0)) (b (φ 0)) i) ^ 2 * (b (φ 0) i) ^ 2 ≤ 1 := by
      have := Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.filter
        (fun i : I (φ 0) => δ₀ * coordS (b (φ 0)) i < normWeight (w (φ 0)) (b (φ 0)) i))
        (f := fun i => (normWeight (w (φ 0)) (b (φ 0)) i) ^ 2 * |b (φ 0) i| ^ 2)
        (fun i => by positivity)
      simp_rw [sq_abs] at this
      have hv0 := hV_eq (φ 0)
      simp_rw [sq_abs] at hv0
      linarith
    linarith
  -- Case split: does some bounded band [δ, L] retain positive variance along a further subsequence?
  by_cases hcase1 : ∃ δ L c₀ : ℝ, 0 < δ ∧ δ ≤ L ∧ 0 < c₀ ∧
      ∀ K : ℕ, ∃ k ≥ K, c₀ ≤ ∑ i ∈ Finset.univ.filter (fun i : I (φ k) =>
        δ ≤ normWeight (w (φ k)) (b (φ k)) i ∧ normWeight (w (φ k)) (b (φ k)) i ≤ L),
        (normWeight (w (φ k)) (b (φ k)) i) ^ 2 * (b (φ k) i) ^ 2
  · -- CASE 1: Bounded band [δ, L] retains variance ≥ c₀ along a further subsequence ψ
    obtain ⟨δ, L, c₀, hδ, hδL, hc₀, hband_freq⟩ := hcase1
    obtain ⟨ψ, hψ_mono, hψ_band⟩ := subseq_of_frequently hband_freq
    have hL_pos : 0 < L := lt_of_lt_of_le hδ hδL
    obtain ⟨C_kern, hCk_pos, hfpt⟩ := finite_parity_test
    let A : ℝ := Real.sqrt (4 * C_kern) + 1
    have hA_pos : 0 < A := by dsimp only [A]; positivity
    have hA2 : C_kern / (2 * A ^ 2) ≤ 1 / 8 := by
      have h1 : Real.sqrt (4 * C_kern) < A := by dsimp only [A]; linarith
      have h2 : (Real.sqrt (4 * C_kern)) ^ 2 = 4 * C_kern := Real.sq_sqrt (by positivity)
      have h3 : 4 * C_kern < A ^ 2 := by nlinarith [Real.sqrt_nonneg (4 * C_kern)]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    -- Pick large fixed m so that (7/8) * (1 - exp(-c₀ / (4 m L²)))^m > 2 * exp(-z² / 2)
    -- Use 1 - exp(-u) ≥ u / 2 for 0 ≤ u ≤ 1, i.e., for m ≥ c₀ / (4 L²):
    -- (1 - exp(-c₀ / (4 m L²)))^m ≥ (c₁ / m)^m where c₁ = c₀ / (8 L²),
    -- while z = m δ - 1/δ - A - 1 ≥ (δ/2) m for large m, so z²/2 ≥ (δ²/8) m² > m log(m / c₁) + log 3!
    let c₁ : ℝ := c₀ / (8 * L ^ 2)
    have hc₁_pos : 0 < c₁ := by dsimp only [c₁]; positivity
    -- Choose m : ℕ large enough
    have hm_exists : ∃ m : ℕ, 1 ≤ m ∧
        c₀ / (4 * (m : ℝ) * L ^ 2) ≤ 1 ∧
        1 ≤ (m : ℝ) * δ - 1 / δ - A - 1 ∧
        2 * Real.exp (-((m : ℝ) * δ - 1 / δ - A - 1) ^ 2 / 2) <
          (7 / 8 : ℝ) * (1 - Real.exp (-(c₀ / (2 * (m : ℝ) * L ^ 2)) / 2)) ^ m := by
      -- Since ((m δ - C₀)^2 / 2) / m → ∞ while log(m / c₁) / m → 0, even simpler:
      -- log(m / c₁) ≤ m / c₁? Better: for u = m / c₁ > 0, log u ≤ √u, or log u ≤ u / K!
      -- Specifically, Real.log y ≤ y - 1 for all y > 0, so for any α > 0,
      -- log(m / c₁) = log(α * (m / c₁)) - log α ≤ α * m / c₁ - 1 - log α!
      -- Choose α = (δ² * c₁) / 16: then α * m / c₁ = (δ² / 16) * m, while (z²/2)/m ≥ (δ²/8) m!
      let C₀ : ℝ := 1 / δ + A + 1
      let α : ℝ := δ ^ 2 * c₁ / 16
      have hα_pos : 0 < α := by dsimp only [α]; positivity
      let M_real : ℝ := max (max 1 (c₀ / (4 * L ^ 2)))
        (max (2 * (C₀ + 1) / δ) (16 / δ ^ 2 * (1 + |Real.log α| + 2)))
      let m : ℕ := Nat.ceil M_real + 1
      have hm1 : 1 ≤ m := by omega
      have hm_gt : M_real < (m : ℝ) := by dsimp only [m]; push_cast; linarith [Nat.le_ceil M_real]
      have hm_ge1 : c₀ / (4 * (m : ℝ) * L ^ 2) ≤ 1 := by
        have h1 : c₀ / (4 * L ^ 2) < (m : ℝ) :=
          lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hm_gt
        rw [div_le_one (by positivity)]
        have h2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * L ^ 2)).mp h1
        have h3 : 4 * (m : ℝ) * L ^ 2 = (m : ℝ) * (4 * L ^ 2) := by ring
        linarith
      have hz_ge : (m : ℝ) * δ / 2 ≤ (m : ℝ) * δ - C₀ := by
        have h1 : 2 * (C₀ + 1) / δ < (m : ℝ) :=
          lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hm_gt
        have := (div_lt_iff₀ hδ).mp h1
        linarith
      have hz1 : 1 ≤ (m : ℝ) * δ - 1 / δ - A - 1 := by
        have h1 : 2 * (C₀ + 1) / δ < (m : ℝ) :=
          lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hm_gt
        have h2 := (div_lt_iff₀ hδ).mp h1
        have h3 : 0 ≤ C₀ := by dsimp only [C₀]; positivity
        dsimp only [C₀] at h2 h3 ⊢; linarith
      refine ⟨m, hm1, hm_ge1, hz1, ?_⟩
      -- Lower bound 1 - exp(-u) ≥ u / 2 for 0 ≤ u ≤ 1 (using exp(-u) ≤ 1 - u + u²/2 ≤ 1 - u/2)
      -- Wait: exp(u) ≥ 1 + u, so exp(-u) = 1 / exp(u) ≤ 1 / (1 + u) = 1 - u / (1 + u) ≤ 1 - u / 2 for u ≤ 1!
      have h1me : c₁ / (m : ℝ) ≤ 1 - Real.exp (-(c₀ / (2 * (m : ℝ) * L ^ 2)) / 2) := by
        set u := c₀ / (4 * (m : ℝ) * L ^ 2)
        have hu_eq : -(c₀ / (2 * (m : ℝ) * L ^ 2)) / 2 = -u := by dsimp only [u]; ring
        have hu_pos : 0 < u := by dsimp only [u]; positivity
        have hu1 : u ≤ 1 := hm_ge1
        have hexp_le : Real.exp (-u) ≤ (1 + u)⁻¹ := by
          rw [Real.exp_neg]
          exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp u])
        have hinv : (1 + u)⁻¹ ≤ 1 - u / 2 := by
          rw [inv_le_iff_one_le_mul₀ (by linarith)]
          nlinarith
        have huc1 : u / 2 = c₁ / (m : ℝ) := by dsimp only [u, c₁]; field_simp [(by positivity : (m : ℝ) ≠ 0), hL_pos.ne']; norm_num
        rw [hu_eq]; linarith [hexp_le, hinv, huc1]
      have hpow_ge : (c₁ / (m : ℝ)) ^ m ≤ (1 - Real.exp (-(c₀ / (2 * (m : ℝ) * L ^ 2)) / 2)) ^ m :=
        pow_le_pow_left₀ (by positivity) h1me m
      -- Show 2 * exp(-z²/2) < (7/8) * (c₁ / m)^m by comparing logs
      have hlog_cmp : Real.log 2 - ((m : ℝ) * δ - C₀) ^ 2 / 2 <
          Real.log (7 / 8 : ℝ) + (m : ℝ) * Real.log (c₁ / (m : ℝ)) := by
        have hlog_mc : Real.log ((m : ℝ) / c₁) ≤ α * ((m : ℝ) / c₁) + |Real.log α| := by
          have h1 : Real.log (α * ((m : ℝ) / c₁)) ≤ α * ((m : ℝ) / c₁) - 1 :=
            Real.log_le_sub_one_of_pos (by positivity)
          rw [Real.log_mul hα_pos.ne' (by positivity)] at h1
          linarith [neg_abs_le (Real.log α)]
        have hlog_inv : -(Real.log (c₁ / (m : ℝ))) = Real.log ((m : ℝ) / c₁) := by
          rw [Real.log_div hc₁_pos.ne' (by positivity), Real.log_div (by positivity) hc₁_pos.ne']; ring
        have hz2 : (m : ℝ) ^ 2 * δ ^ 2 / 8 ≤ ((m : ℝ) * δ - C₀) ^ 2 / 2 := by
          have := pow_le_pow_left₀ (by positivity) hz_ge 2
          nlinarith
        have hm_big : 16 / δ ^ 2 * (1 + |Real.log α| + 2) < (m : ℝ) :=
          lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hm_gt
        have hm_big' : (1 + |Real.log α| + 2) < (m : ℝ) * (δ ^ 2 / 16) := by
          have hrew : (16 * (1 + |Real.log α| + 2)) / δ ^ 2 = 16 / δ ^ 2 * (1 + |Real.log α| + 2) := by ring
          have := (div_lt_iff₀ (sq_pos_of_pos hδ)).mp (hrew.symm ▸ hm_big)
          linarith
        have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hlog78 : -1 ≤ Real.log (7 / 8 : ℝ) := by
          have h1 : Real.log (8 / 7 : ℝ) ≤ 8 / 7 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
          have h2 : Real.log (7 / 8 : ℝ) = -Real.log (8 / 7 : ℝ) := by
            rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]; ring
          linarith
        have hαm : α * ((m : ℝ) / c₁) = (m : ℝ) * (δ ^ 2 / 16) := by
          dsimp only [α]; field_simp [hc₁_pos.ne']
        have hmul_m : (m : ℝ) * Real.log ((m : ℝ) / c₁) ≤
            (m : ℝ) ^ 2 * (δ ^ 2 / 16) + (m : ℝ) * |Real.log α| := by
          have := mul_le_mul_of_nonneg_left hlog_mc (Nat.cast_nonneg m)
          rw [hαm] at this; nlinarith
        have hm_ge_one : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        nlinarith [hlog_inv, hz2, hm_big', hlog2, hlog78, hmul_m, hm_ge_one]
      have hexp_lt := Real.exp_lt_exp.mpr hlog_cmp
      rw [Real.exp_sub, Real.exp_log (by norm_num), Real.exp_add, Real.exp_log (by norm_num),
        mul_comm (m : ℝ) (Real.log (c₁ / (m : ℝ))),
        ← Real.rpow_def_of_pos (by positivity), Real.rpow_natCast] at hexp_lt
      have heq_z : (m : ℝ) * δ - 1 / δ - A - 1 = (m : ℝ) * δ - C₀ := by dsimp only [C₀]; ring
      rw [div_eq_mul_inv, ← Real.exp_neg] at hexp_lt
      calc 2 * Real.exp (-((m : ℝ) * δ - 1 / δ - A - 1) ^ 2 / 2)
          = 2 * Real.exp (-(((m : ℝ) * δ - C₀) ^ 2 / 2)) := by rw [heq_z]; congr 2; ring
        _ < (7 / 8 : ℝ) * (c₁ / (m : ℝ)) ^ m := hexp_lt
        _ ≤ (7 / 8 : ℝ) * (1 - Real.exp (-(c₀ / (2 * (m : ℝ) * L ^ 2)) / 2)) ^ m :=
            mul_le_mul_of_nonneg_left hpow_ge (by norm_num)
    obtain ⟨m, hm1, _, hz1, hcontra_m⟩ := hm_exists
    let z : ℝ := (m : ℝ) * δ - 1 / δ - A - 1
    -- For all sufficiently large j along φ ∘ ψ, max_{i ∈ B} b_i² ≤ (c₀ / L²) / (2 m)
    have hinf_small : ∀ᶠ j in atTop,
        ∀ i : I (φ (ψ j)), normWeight (w (φ (ψ j))) (b (φ (ψ j))) i * |b (φ (ψ j)) i| ≤
          δ * Real.sqrt (c₀ / (2 * (m : ℝ) * L ^ 2)) := by
      have hε_pos : 0 < δ * Real.sqrt (c₀ / (2 * (m : ℝ) * L ^ 2)) := by positivity
      have hev := hinf _ hε_pos
      exact ((hφ_mono.comp hψ_mono).tendsto_atTop).eventually hev
    -- Therefore eventually along φ ∘ ψ, approxError ≥ (7/8) * (1 - exp(-s_min / 2))^m
    have hlb_ev : ∀ᶠ j in atTop,
        (7 / 8 : ℝ) * (1 - Real.exp (-(c₀ / (2 * (m : ℝ) * L ^ 2)) / 2)) ^ m ≤
          approxError conv (w (φ (ψ j))) (b (φ (ψ j)))
            (totalS (w (φ (ψ j))) (b (φ (ψ j))) + z * totalT (w (φ (ψ j))) (b (φ (ψ j)))) := by
      filter_upwards [hinf_small] with j hj
      rw [hscale_eq (φ (ψ j)) z]
      set n := φ (ψ j)
      let B : Finset (I n) := Finset.univ.filter fun i =>
        δ ≤ normWeight (w n) (b n) i ∧ normWeight (w n) (b n) i ≤ L
      have hB_sum : c₀ / L ^ 2 ≤ ∑ i ∈ B, |b n i| ^ 2 := by
        have h1 := hψ_band j
        have h2 : ∑ i ∈ B, (normWeight (w n) (b n) i) ^ 2 * (b n i) ^ 2 ≤
            L ^ 2 * ∑ i ∈ B, |b n i| ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i hi => ?_
          have hhi : normWeight (w n) (b n) i ≤ L := (Finset.mem_filter.mp hi).2.2
          have hhi0 : 0 ≤ normWeight (w n) (b n) i := div_nonneg (hw n i).le (hT n).le
          rw [sq_abs]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hhi0 hhi 2) (sq_nonneg _)
        rw [div_le_iff₀ (sq_pos_of_pos hL_pos)]; linarith
      have hB_max : ∀ i ∈ B, |b n i| ^ 2 ≤ (c₀ / L ^ 2) / (2 * (m : ℝ)) := by
        intro i hi
        have hhi : δ ≤ normWeight (w n) (b n) i := (Finset.mem_filter.mp hi).2.1
        have hbi : |b n i| ≤ Real.sqrt (c₀ / (2 * (m : ℝ) * L ^ 2)) := by
          have h1 := hj i
          have h2 : δ * |b n i| ≤ normWeight (w n) (b n) i * |b n i| :=
            mul_le_mul_of_nonneg_right hhi (abs_nonneg _)
          exact le_of_mul_le_mul_left (h2.trans h1) hδ
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hbi 2
        rw [Real.sq_sqrt (by positivity)] at hsq
        have heq : c₀ / (2 * (m : ℝ) * L ^ 2) = (c₀ / L ^ 2) / (2 * (m : ℝ)) := by ring
        rwa [heq] at hsq
      obtain ⟨G, hGB, hGdisj, hGsum⟩ := greedy_partition (B := B)
        (a := fun i => |b n i| ^ 2) (fun _ _ => sq_nonneg _) hm1 (by positivity) hB_sum hB_max
      have hS_nn : 0 ≤ totalS (normWeight (w n) (b n)) (fun i => |b n i|) := by
        unfold totalS totalW totalR; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_nonneg fun i _ => ?_
        have hs1 : coordS (fun j => |b n j|) i ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [abs_nonneg (b n i)])
        have hnw : 0 < normWeight (w n) (b n) i := div_pos (hw n i) (hT n)
        have : normWeight (w n) (b n) i * coordS (fun j => |b n j|) i ≤ normWeight (w n) (b n) i :=
          mul_le_of_le_one_right hnw.le hs1
        linarith
      have hdz : 0 ≤ totalS (normWeight (w n) (b n)) (fun i => |b n i|) + z := by
        dsimp only [z]; linarith [hS_nn, hz1]
      have hlb := band_product_lower_bound
        (w := normWeight (w n) (b n)) (b := fun i => |b n i|)
        (fun i => div_pos (hw n i) (hT n)) (fun i => abs_nonneg _) (fun i => hb n i)
        (hV_eq n) hδ (fun i hi => (Finset.mem_filter.mp hi).2.1)
        (s_min := c₀ / (2 * (m : ℝ) * L ^ 2)) (by positivity)
        G hGB hGdisj (fun r => by
          have := hGsum r
          have heq : (c₀ / L ^ 2) / (2 * (m : ℝ)) = c₀ / (2 * (m : ℝ) * L ^ 2) := by ring
          rwa [heq] at this)
        hCk_pos hA_pos hA2 (fun hw' hb0' hb1' => hfpt hw' hb0' hb1' hA_pos) conv hdz
      exact hlb
    -- Take limit j → ∞ along φ ∘ ψ
    have hlim : Tendsto
        (fun j => approxError conv (w (φ (ψ j))) (b (φ (ψ j)))
          (totalS (w (φ (ψ j))) (b (φ (ψ j))) + z * totalT (w (φ (ψ j))) (b (φ (ψ j)))))
        atTop (nhds (limitFactor conv * stdGaussianCDF (-z))) :=
      (hconv z).comp ((hφ_mono.comp hψ_mono).tendsto_atTop)
    have hlim_ge : (7 / 8 : ℝ) * (1 - Real.exp (-(c₀ / (2 * (m : ℝ) * L ^ 2)) / 2)) ^ m ≤
        limitFactor conv * stdGaussianCDF (-z) :=
      ge_of_tendsto hlim hlb_ev
    -- Contradict upper bound on limitFactor conv * stdGaussianCDF (-z)
    have hlf_le2 : limitFactor conv ≤ 2 := by cases conv <;> norm_num [limitFactor]
    have hcdf_le : stdGaussianCDF (-z) ≤ Real.exp (-z ^ 2 / 2) := by
      have h1 := stdGaussianCDF_neg_le (by linarith : 0 < z)
      have h2 : (Real.sqrt (2 * Real.pi) * z)⁻¹ ≤ 1 := by
        rw [inv_le_one_iff₀]; right
        have hpi : 1 ≤ Real.sqrt (2 * Real.pi) :=
          Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
        nlinarith
      calc stdGaussianCDF (-z) ≤ (Real.sqrt (2 * Real.pi) * z)⁻¹ * Real.exp (-z ^ 2 / 2) := h1
        _ ≤ 1 * Real.exp (-z ^ 2 / 2) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        _ = Real.exp (-z ^ 2 / 2) := one_mul _
    have hlim_le : limitFactor conv * stdGaussianCDF (-z) ≤ 2 * Real.exp (-z ^ 2 / 2) :=
      mul_le_mul hlf_le2 hcdf_le (by
        unfold stdGaussianCDF
        exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
          (MeasureTheory.setIntegral_nonneg measurableSet_Iic fun _ _ => (Real.exp_pos _).le))
        (by norm_num)
    dsimp only [z] at hlim_ge hlim_le
    linarith [hcontra_m, hlim_ge, hlim_le]
  · -- CASE 2: Every bounded band [δ, L] has vanishing variance along φ
    have hband_zero : ∀ δ L : ℝ, 0 < δ → δ ≤ L →
        Tendsto (fun k => ∑ i ∈ Finset.univ.filter (fun i : I (φ k) =>
          δ ≤ normWeight (w (φ k)) (b (φ k)) i ∧ normWeight (w (φ k)) (b (φ k)) i ≤ L),
          (normWeight (w (φ k)) (b (φ k)) i) ^ 2 * (b (φ k) i) ^ 2) atTop (nhds 0) := by
      intro δ L hδ hδL
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hno : ¬ ∀ K : ℕ, ∃ k ≥ K, ε ≤ ∑ i ∈ Finset.univ.filter (fun i : I (φ k) =>
          δ ≤ normWeight (w (φ k)) (b (φ k)) i ∧ normWeight (w (φ k)) (b (φ k)) i ≤ L),
          (normWeight (w (φ k)) (b (φ k)) i) ^ 2 * (b (φ k) i) ^ 2 :=
        fun h => hcase1 ⟨δ, L, ε, hδ, hδL, hε, h⟩
      have hexK : ∃ K : ℕ, ∀ k ≥ K, ∑ i ∈ Finset.univ.filter (fun i : I (φ k) =>
          δ ≤ normWeight (w (φ k)) (b (φ k)) i ∧ normWeight (w (φ k)) (b (φ k)) i ≤ L),
          (normWeight (w (φ k)) (b (φ k)) i) ^ 2 * (b (φ k) i) ^ 2 < ε := by
        by_contra h
        apply hno; intro K
        by_contra h2
        exact h ⟨K, fun k hk => by by_contra hge; exact h2 ⟨k, hk, not_lt.mp hge⟩⟩
      obtain ⟨K, hK⟩ := hexK
      refine ⟨K, fun k hk => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun i _ => by positivity)]
      exact hK k hk
    let η : ℝ := min (1 / 16) (v / 32)
    have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
    have hη1 : η < 1 / 8 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    obtain ⟨c_sm, C_sm, hc_sm, hC_sm, hsmooth⟩ := smoothing_estimate hη0 hη1
    -- Pick x₀ ≥ 4 large enough that c_sm / x₀ < δ₀ and for ALL x ≥ x₀:
    -- C_sm * exp(-(1/2 + v/4) * x²) < (√(2π))⁻¹ * exp(-(x + 1)² / 2)
    let B_log : ℝ := |Real.log (C_sm * Real.sqrt (2 * Real.pi))| + 2
    let x₀ : ℝ := max (max 4 (c_sm / δ₀ + 1)) (max (16 / v) (Real.sqrt (8 * B_log / v) + 4 / v + 2))
    have hx₀_ge4 : 4 ≤ x₀ := (le_max_left _ _).trans (le_max_left _ _)
    have hx₀_pos : 0 < x₀ := by linarith
    have hx₀_gap : ∀ x : ℝ, x₀ ≤ x →
        C_sm * Real.exp ((-1 + (1 - v) / 2 + 3 * η) * x ^ 2) <
          (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x + 1) ^ 2 / 2) := by
      intro x hx
      have hηv : 3 * η ≤ v / 4 := by have := min_le_right (1 / 16 : ℝ) (v / 32); linarith
      have hexp_le : (-1 + (1 - v) / 2 + 3 * η) * x ^ 2 ≤ -(1 / 2 + v / 4) * x ^ 2 := by
        nlinarith [sq_nonneg x]
      have hx_v1 : 16 / v ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
      have hBlog_pos : 0 < B_log := by dsimp only [B_log]; linarith [abs_nonneg (Real.log (C_sm * Real.sqrt (2 * Real.pi)))]
      have hx_v2 : Real.sqrt (8 * B_log / v) < x := by
        have h1 : Real.sqrt (8 * B_log / v) + 4 / v + 2 ≤ x :=
          ((le_max_right _ _).trans (le_max_right _ _)).trans hx
        have : 0 < 4 / v := by positivity
        linarith
      have hx2_gt : 8 * B_log / v < x ^ 2 := by
        have hsq : (Real.sqrt (8 * B_log / v)) ^ 2 < x ^ 2 := by
          nlinarith [hx_v2, Real.sqrt_nonneg (8 * B_log / v)]
        rwa [Real.sq_sqrt (by positivity)] at hsq
      have hvx2 : 8 * B_log < v * x ^ 2 := by
        have := (div_lt_iff₀ hv_pos).mp hx2_gt; linarith
      have hx_lin : x + 1 / 2 ≤ v * x ^ 2 / 8 := by
        have h1 : 16 ≤ x * v := (div_le_iff₀ hv_pos).mp hx_v1
        have hx4 : 4 ≤ x := hx₀_ge4.trans hx
        have h2 : 16 * x ≤ v * x ^ 2 := by nlinarith
        linarith
      have hB_gt : Real.log (C_sm * Real.sqrt (2 * Real.pi)) < v * x ^ 2 / 4 - (x + 1 / 2) := by
        have h1 : Real.log (C_sm * Real.sqrt (2 * Real.pi)) ≤ B_log - 2 := by
          dsimp only [B_log]; linarith [le_abs_self (Real.log (C_sm * Real.sqrt (2 * Real.pi)))]
        linarith
      have hlog_ineq : Real.log (C_sm * Real.sqrt (2 * Real.pi)) + (-(1 / 2 + v / 4) * x ^ 2) <
          -(x + 1) ^ 2 / 2 := by
        have : -(x + 1) ^ 2 / 2 - (-(1 / 2 + v / 4) * x ^ 2) = v * x ^ 2 / 4 - (x + 1 / 2) := by ring
        linarith
      have hexp_lt := Real.exp_lt_exp.mpr hlog_ineq
      rw [Real.exp_add, Real.exp_log (mul_pos hC_sm (Real.sqrt_pos.mpr (by positivity)))] at hexp_lt
      have hdiv := (lt_inv_mul_iff₀ (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi))).mpr (by
        have : Real.sqrt (2 * Real.pi) * (C_sm * Real.exp (-(1 / 2 + v / 4) * x ^ 2)) =
            C_sm * Real.sqrt (2 * Real.pi) * Real.exp (-(1 / 2 + v / 4) * x ^ 2) := by ring
        rwa [this])
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hC_sm.le).trans_lt hdiv
    -- Dyadic pigeonhole over K > 4 / (c_sm * η) values x_j = 2^j * x₀
    let K : ℕ := Nat.ceil (4 / (c_sm * η)) + 1
    have hK_gt : 4 / (c_sm * η) < (K : ℝ) := by
      dsimp only [K]; push_cast; linarith [Nat.le_ceil (4 / (c_sm * η))]
    let x_dyad : Fin K → ℝ := fun j => (2 : ℝ) ^ (j : ℕ) * x₀
    -- For every k, there exists j : Fin K with ∑_{h_i > (c_sm / x_j) s_i} (h_i s_i b_i²) / x_j ≤ η / 2
    have hdyad_exists : ∀ k : ℕ, ∃ j : Fin K,
        ∑ i ∈ Finset.univ.filter (fun i : I (φ k) => (c_sm / x_dyad j) * coordS (b (φ k)) i < normWeight (w (φ k)) (b (φ k)) i),
          normWeight (w (φ k)) (b (φ k)) i * coordS (b (φ k)) i * (b (φ k) i) ^ 2 / x_dyad j ≤ η / 2 := by
      intro k
      set n := φ k
      -- Sum over all j : Fin K is at most 2 / c_sm
      have htot_sum : ∑ j : Fin K,
          ∑ i ∈ Finset.univ.filter (fun i : I n => (c_sm / x_dyad j) * coordS (b n) i < normWeight (w n) (b n) i),
            normWeight (w n) (b n) i * coordS (b n) i * (b n i) ^ 2 / x_dyad j ≤ 2 / c_sm := by
        have hswap : ∑ j : Fin K,
            ∑ i ∈ Finset.univ.filter (fun i : I n => (c_sm / x_dyad j) * coordS (b n) i < normWeight (w n) (b n) i),
              normWeight (w n) (b n) i * coordS (b n) i * (b n i) ^ 2 / x_dyad j =
            ∑ i : I n, normWeight (w n) (b n) i * coordS (b n) i * (b n i) ^ 2 *
              ∑ j ∈ Finset.univ.filter (fun j : Fin K => (c_sm / x_dyad j) * coordS (b n) i < normWeight (w n) (b n) i),
                (x_dyad j)⁻¹ := by
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> ring
        rw [hswap]
        have hterm_le : ∀ i : I n,
            normWeight (w n) (b n) i * coordS (b n) i * (b n i) ^ 2 *
              ∑ j ∈ Finset.univ.filter (fun j : Fin K => (c_sm / x_dyad j) * coordS (b n) i < normWeight (w n) (b n) i),
                (x_dyad j)⁻¹ ≤ (2 / c_sm) * ((normWeight (w n) (b n) i) ^ 2 * |b n i| ^ 2) := by
          intro i
          let S_i : Finset (Fin K) := Finset.univ.filter
            (fun j : Fin K => (c_sm / x_dyad j) * coordS (b n) i < normWeight (w n) (b n) i)
          by_cases hSne : S_i.Nonempty
          · obtain ⟨j₀, hj₀S, hj₀min⟩ := S_i.exists_min_image (fun j : Fin K => (j : ℕ)) hSne
            have hgeom : ∑ j ∈ S_i, (x_dyad j)⁻¹ ≤ 2 * (x_dyad j₀)⁻¹ := by
              -- Every j ∈ S_i has (j₀ : ℕ) ≤ (j : ℕ), so (x_dyad j)⁻¹ = (1/2)^(j - j₀) * (x_dyad j₀)⁻¹
              have hsub_sum : ∑ j ∈ S_i, (x_dyad j)⁻¹ ≤
                  (x_dyad j₀)⁻¹ * ∑ m ∈ Finset.range K, ((1 / 2 : ℝ)) ^ m := by
                rw [Finset.mul_sum]
                have h1 : ∑ j ∈ S_i, (x_dyad j)⁻¹ =
                    ∑ j ∈ S_i, (x_dyad j₀)⁻¹ * ((1 / 2 : ℝ)) ^ ((j : ℕ) - (j₀ : ℕ)) := by
                  refine Finset.sum_congr rfl fun j hj => ?_
                  have hle : (j₀ : ℕ) ≤ (j : ℕ) := hj₀min j hj
                  dsimp only [x_dyad]
                  have hpow : (2 : ℝ) ^ (j : ℕ) = (2 : ℝ) ^ (j₀ : ℕ) * (2 : ℝ) ^ ((j : ℕ) - (j₀ : ℕ)) := by
                    rw [← pow_add, Nat.add_sub_of_le hle]
                  rw [hpow, one_div, inv_pow]; field_simp
                rw [h1]
                -- Map j ↦ (j : ℕ) - (j₀ : ℕ) injectively into range K
                have hinj : Set.InjOn (fun j : Fin K => (j : ℕ) - (j₀ : ℕ)) S_i := by
                  intro j₁ hj₁ j₂ hj₂ heq
                  dsimp only at heq
                  have h1' := hj₀min j₁ hj₁
                  have h2' := hj₀min j₂ hj₂
                  exact Fin.ext (by omega)
                rw [← Finset.sum_image (f := fun m => (x_dyad j₀)⁻¹ * (1 / 2 : ℝ) ^ m) hinj]
                refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) (fun _ _ _ => by positivity)
                obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hm
                have hjlt : (j : ℕ) < K := j.2
                exact Finset.mem_range.mpr (by omega)
              have hrange : ∑ m ∈ Finset.range K, ((1 / 2 : ℝ)) ^ m ≤ 2 := by
                rw [geom_sum_eq (by norm_num)]
                have h0 : 0 ≤ ((1 / 2 : ℝ)) ^ K := by positivity
                have heq : (((1 / 2 : ℝ)) ^ K - 1) / ((1 / 2 : ℝ) - 1) = 2 * (1 - ((1 / 2 : ℝ)) ^ K) := by ring
                linarith
              calc ∑ j ∈ S_i, (x_dyad j)⁻¹
                  ≤ (x_dyad j₀)⁻¹ * ∑ m ∈ Finset.range K, ((1 / 2 : ℝ)) ^ m := hsub_sum
                _ ≤ (x_dyad j₀)⁻¹ * 2 := mul_le_mul_of_nonneg_left hrange (by dsimp [x_dyad]; positivity)
                _ = 2 * (x_dyad j₀)⁻¹ := mul_comm _ _
            have hj₀_ineq : (c_sm / x_dyad j₀) * coordS (b n) i < normWeight (w n) (b n) i :=
              (Finset.mem_filter.mp hj₀S).2
            have hxj₀ : 0 < x_dyad j₀ := by dsimp [x_dyad]; positivity
            have hcs : coordS (b n) i * (x_dyad j₀)⁻¹ ≤ normWeight (w n) (b n) i / c_sm := by
              rw [le_div_iff₀ hc_sm]
              have : c_sm * (coordS (b n) i * (x_dyad j₀)⁻¹) = (c_sm / x_dyad j₀) * coordS (b n) i := by ring
              linarith
            rw [sq_abs]
            calc normWeight (w n) (b n) i * coordS (b n) i * (b n i) ^ 2 * ∑ j ∈ S_i, (x_dyad j)⁻¹
                ≤ normWeight (w n) (b n) i * coordS (b n) i * (b n i) ^ 2 * (2 * (x_dyad j₀)⁻¹) :=
                  mul_le_mul_of_nonneg_left hgeom (mul_nonneg (mul_nonneg (div_nonneg (hw n i).le (hT n).le) (Real.sqrt_nonneg _)) (sq_nonneg _))
              _ = 2 * normWeight (w n) (b n) i * (b n i) ^ 2 * (coordS (b n) i * (x_dyad j₀)⁻¹) := by ring
              _ ≤ 2 * normWeight (w n) (b n) i * (b n i) ^ 2 * (normWeight (w n) (b n) i / c_sm) :=
                  mul_le_mul_of_nonneg_left hcs (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (hw n i).le (hT n).le)) (sq_nonneg _))
              _ = (2 / c_sm) * ((normWeight (w n) (b n) i) ^ 2 * (b n i) ^ 2) := by ring
          · change normWeight (w n) (b n) i * coordS (b n) i * (b n i) ^ 2 * ∑ j ∈ S_i, (x_dyad j)⁻¹ ≤ _
            rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.sum_empty, mul_zero]
            positivity
        calc _ ≤ ∑ i : I n, (2 / c_sm) * ((normWeight (w n) (b n) i) ^ 2 * |b n i| ^ 2) :=
              Finset.sum_le_sum fun i _ => hterm_le i
          _ = (2 / c_sm) * ∑ i : I n, (normWeight (w n) (b n) i) ^ 2 * |b n i| ^ 2 :=
              (Finset.mul_sum _ _ _).symm
          _ = 2 / c_sm := by rw [hV_eq n, mul_one]
      -- If every j had sum > η / 2, total sum would be > K * (η / 2) > 2 / c_sm, contradiction
      by_contra hall
      have hgt : ∀ j : Fin K, η / 2 <
          ∑ i ∈ Finset.univ.filter (fun i : I n => (c_sm / x_dyad j) * coordS (b n) i < normWeight (w n) (b n) i),
            normWeight (w n) (b n) i * coordS (b n) i * (b n i) ^ 2 / x_dyad j :=
        fun j => not_le.mp fun h => hall ⟨j, h⟩
      have hsum_gt : (K : ℝ) * (η / 2) <
          ∑ j : Fin K,
            ∑ i ∈ Finset.univ.filter (fun i : I n => (c_sm / x_dyad j) * coordS (b n) i < normWeight (w n) (b n) i),
              normWeight (w n) (b n) i * coordS (b n) i * (b n i) ^ 2 / x_dyad j := by
        have hK_ne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        calc (K : ℝ) * (η / 2) = ∑ _j : Fin K, (η / 2) := by simp
          _ < _ := Finset.sum_lt_sum_of_nonempty hK_ne fun j _ => hgt j
      have hK_big : 2 / c_sm < (K : ℝ) * (η / 2) := by
        have h1 := (div_lt_iff₀ (mul_pos hc_sm hη0)).mp hK_gt
        rw [div_lt_iff₀ hc_sm]; linarith
      linarith
    -- By pigeonhole over Fin K, some fixed j₀ works for infinitely many k
    have hex_j₀ : ∃ j₀ : Fin K, ∀ M : ℕ, ∃ k ≥ M,
        ∑ i ∈ Finset.univ.filter (fun i : I (φ k) => (c_sm / x_dyad j₀) * coordS (b (φ k)) i < normWeight (w (φ k)) (b (φ k)) i),
          normWeight (w (φ k)) (b (φ k)) i * coordS (b (φ k)) i * (b (φ k) i) ^ 2 / x_dyad j₀ ≤ η / 2 := by
      by_contra hnone
      have hbound : ∀ j : Fin K, ∃ M : ℕ, ∀ k ≥ M,
          ¬ (∑ i ∈ Finset.univ.filter (fun i : I (φ k) => (c_sm / x_dyad j) * coordS (b (φ k)) i < normWeight (w (φ k)) (b (φ k)) i),
              normWeight (w (φ k)) (b (φ k)) i * coordS (b (φ k)) i * (b (φ k) i) ^ 2 / x_dyad j ≤ η / 2) := by
        intro j
        by_contra h
        exact hnone ⟨j, fun M => by by_contra h2; exact h ⟨M, fun k hk hle => h2 ⟨k, hk, hle⟩⟩⟩
      choose M_of hM_of using hbound
      let M_max : ℕ := Finset.univ.sup M_of
      obtain ⟨j, hj⟩ := hdyad_exists M_max
      exact hM_of j M_max (Finset.le_sup (Finset.mem_univ j)) hj
    obtain ⟨j₀, hj₀_freq⟩ := hex_j₀
    obtain ⟨ψ, hψ_mono, hψ_dyad⟩ := subseq_of_frequently hj₀_freq
    let x : ℝ := x_dyad j₀
    have hx_ge_x₀ : x₀ ≤ x := by
      dsimp only [x, x_dyad]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (j₀ : ℕ) := one_le_pow₀ (by norm_num)
      nlinarith
    have hx2 : 2 ≤ x := by linarith
    have hx_pos : 0 < x := by linarith
    have hcx_lt_δ₀ : c_sm / x < δ₀ := by
      have h1 : c_sm / δ₀ + 1 ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx_ge_x₀
      rw [div_lt_iff₀ hx_pos]
      have h2 := (div_le_iff₀ hδ₀).mp (by linarith : c_sm / δ₀ ≤ x - 1)
      linarith
    -- Show ∑_{h_i ≥ c_sm / (2 x)} b_i² → 0 along φ ∘ ψ
    have hA1_zero : Tendsto (fun m =>
        ∑ i ∈ Finset.univ.filter (fun i : I (φ (ψ m)) => c_sm / (2 * x) ≤ normWeight (w (φ (ψ m))) (b (φ (ψ m))) i),
          |b (φ (ψ m)) i| ^ 2) atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let δ₁ : ℝ := c_sm / (2 * x)
      have hδ₁ : 0 < δ₁ := by dsimp only [δ₁]; positivity
      let L₁ : ℝ := max δ₁ (Real.sqrt (2 / ε) + 1)
      have hδ₁L₁ : δ₁ ≤ L₁ := le_max_left _ _
      have hL₁_sq : 1 / L₁ ^ 2 ≤ ε / 2 := by
        have h1 : Real.sqrt (2 / ε) < L₁ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
        have h2 : 2 / ε < L₁ ^ 2 := by
          have := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
          rwa [Real.sq_sqrt (by positivity)] at this
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have := (div_lt_iff₀ hε).mp h2
        linarith
      have hband_tend := (hband_zero δ₁ L₁ hδ₁ hδ₁L₁).comp hψ_mono.tendsto_atTop
      rw [Metric.tendsto_atTop] at hband_tend
      obtain ⟨M, hM⟩ := hband_tend (δ₁ ^ 2 * (ε / 2)) (by positivity)
      refine ⟨M, fun m hm => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)]
      set n := φ (ψ m)
      have hband_lt : ∑ i ∈ Finset.univ.filter (fun i : I n =>
          δ₁ ≤ normWeight (w n) (b n) i ∧ normWeight (w n) (b n) i ≤ L₁),
          (normWeight (w n) (b n) i) ^ 2 * (b n i) ^ 2 < δ₁ ^ 2 * (ε / 2) := by
        have h1 := hM m hm
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun i _ => by positivity)] at h1
        exact h1
      -- Split {h ≥ δ₁} into {δ₁ ≤ h ≤ L₁} and {h > L₁}
      have hsplit := Finset.sum_filter_add_sum_filter_not
        (Finset.univ.filter fun i : I n => δ₁ ≤ normWeight (w n) (b n) i)
        (fun i : I n => normWeight (w n) (b n) i ≤ L₁)
        (fun i : I n => |b n i| ^ 2)
      rw [← hsplit]
      have hpart1 : ∑ i ∈ (Finset.univ.filter fun i : I n => δ₁ ≤ normWeight (w n) (b n) i).filter
          (fun i => normWeight (w n) (b n) i ≤ L₁), |b n i| ^ 2 < ε / 2 := by
        have h1 : δ₁ ^ 2 * ∑ i ∈ (Finset.univ.filter fun i : I n => δ₁ ≤ normWeight (w n) (b n) i).filter
            (fun i => normWeight (w n) (b n) i ≤ L₁), |b n i| ^ 2 ≤
            ∑ i ∈ Finset.univ.filter (fun i : I n =>
              δ₁ ≤ normWeight (w n) (b n) i ∧ normWeight (w n) (b n) i ≤ L₁),
              (normWeight (w n) (b n) i) ^ 2 * (b n i) ^ 2 := by
          rw [Finset.mul_sum, Finset.filter_filter]
          refine Finset.sum_le_sum fun i hi => ?_
          rw [sq_abs]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ₁.le (Finset.mem_filter.mp hi).2.1 2) (sq_nonneg _)
        exact lt_of_mul_lt_mul_left (lt_of_le_of_lt h1 hband_lt) (sq_nonneg δ₁)
      have hpart2 : ∑ i ∈ (Finset.univ.filter fun i : I n => δ₁ ≤ normWeight (w n) (b n) i).filter
          (fun i => ¬ normWeight (w n) (b n) i ≤ L₁), |b n i| ^ 2 ≤ 1 / L₁ ^ 2 := by
        have hL₁_pos : 0 < L₁ := lt_of_lt_of_le hδ₁ hδ₁L₁
        rw [le_div_iff₀ (sq_pos_of_pos hL₁_pos), mul_comm, Finset.mul_sum]
        calc ∑ i ∈ (Finset.univ.filter fun i : I n => δ₁ ≤ normWeight (w n) (b n) i).filter
              (fun i => ¬ normWeight (w n) (b n) i ≤ L₁), L₁ ^ 2 * |b n i| ^ 2
            ≤ ∑ i ∈ (Finset.univ.filter fun i : I n => δ₁ ≤ normWeight (w n) (b n) i).filter
              (fun i => ¬ normWeight (w n) (b n) i ≤ L₁), (normWeight (w n) (b n) i) ^ 2 * |b n i| ^ 2 := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hgt : L₁ < normWeight (w n) (b n) i := not_le.mp (Finset.mem_filter.mp hi).2
              exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL₁_pos.le hgt.le 2) (sq_nonneg _)
          _ ≤ ∑ i : I n, (normWeight (w n) (b n) i) ^ 2 * |b n i| ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun i => by positivity
          _ = 1 := hV_eq n
      linarith
    -- Apply three_part_upper_bound for every m along φ ∘ ψ
    have hub_m : ∀ m : ℕ,
        approxError conv (w (φ (ψ m))) (b (φ (ψ m)))
          (totalS (w (φ (ψ m))) (b (φ (ψ m))) + x * totalT (w (φ (ψ m))) (b (φ (ψ m)))) ≤
        Real.sqrt (Real.exp (∑ i ∈ Finset.univ.filter (fun i : I (φ (ψ m)) =>
            c_sm / (2 * x) ≤ normWeight (w (φ (ψ m))) (b (φ (ψ m))) i), |b (φ (ψ m)) i| ^ 2) - 1) +
          C_sm * Real.exp ((-1 + (1 - v) / 2 + 3 * η) * x ^ 2) := by
      intro m
      rw [hscale_eq (φ (ψ m)) x]
      set n := φ (ψ m)
      have hs_eq : ∀ i : I n, coordS (fun j => |b n j|) i = coordS (b n) i := fun i => by
        unfold coordS; simp [sq_abs]
      refine three_part_upper_bound (w := normWeight (w n) (b n)) (b := fun i => |b n i|)
        (fun i => div_pos (hw n i) (hT n)) (fun i => abs_nonneg _) (fun i => hb n i)
        hη0 hη1 hc_sm hv_pos.le hv_le1 hx2 hsmooth ?_ ?_ conv
      · -- R(A₂) ≤ η * x
        have hdyad := hψ_dyad m
        have h43 : ∑ i ∈ Finset.univ.filter (fun i : I n =>
            normWeight (w n) (b n) i < c_sm / (2 * x) ∧ (c_sm / x) * coordS (fun j => |b n j|) i < normWeight (w n) (b n) i),
            normWeight (w n) (b n) i * coordS (fun j => |b n j|) i ≤
            (4 / 3 : ℝ) * x *
              ∑ i ∈ Finset.univ.filter (fun i : I n => (c_sm / x) * coordS (b n) i < normWeight (w n) (b n) i),
                normWeight (w n) (b n) i * coordS (b n) i * (b n i) ^ 2 / x := by
          rw [Finset.mul_sum]
          refine le_trans (Finset.sum_le_sum fun i hi => ?_)
            (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => by
              have h' := (Finset.mem_filter.mp hi).2
              rw [hs_eq] at h'
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'.2⟩)
              (fun i _ _ => by
                have : 0 ≤ normWeight (w n) (b n) i := div_nonneg (hw n i).le (hT n).le
                have : 0 ≤ coordS (b n) i := Real.sqrt_nonneg _
                positivity))
          have h' := (Finset.mem_filter.mp hi).2
          rw [hs_eq] at h' ⊢
          have hs_lt : coordS (b n) i < 1 / 2 := by
            have h1 : (c_sm / x) * coordS (b n) i < c_sm / (2 * x) := lt_trans h'.2 h'.1
            have hcx : 0 < c_sm / x := by positivity
            have h2 : c_sm / (2 * x) = (c_sm / x) * (1 / 2) := by ring
            rw [h2] at h1
            exact lt_of_mul_lt_mul_left h1 hcx.le
          have hb2_gt : 3 / 4 < (b n i) ^ 2 := by
            have hsq : (coordS (b n) i) ^ 2 = 1 - (b n i) ^ 2 :=
              Real.sq_sqrt (by nlinarith [abs_le.mp (hb n i)])
            have hnn : 0 ≤ coordS (b n) i := Real.sqrt_nonneg _
            nlinarith
          have hrew : (4 / 3 : ℝ) * x * (normWeight (w n) (b n) i * coordS (b n) i * (b n i) ^ 2 / x) =
              normWeight (w n) (b n) i * coordS (b n) i * ((4 / 3 : ℝ) * (b n i) ^ 2) := by
            field_simp [hx_pos.ne']
          rw [hrew]
          have h1 : (1 : ℝ) ≤ (4 / 3 : ℝ) * (b n i) ^ 2 := by linarith
          have hnn : 0 ≤ normWeight (w n) (b n) i * coordS (b n) i :=
            mul_nonneg (div_nonneg (hw n i).le (hT n).le) (Real.sqrt_nonneg _)
          nlinarith
        have h2 : (4 / 3 : ℝ) * x * (η / 2) ≤ η * x := by nlinarith
        exact h43.trans ((mul_le_mul_of_nonneg_left hdyad (by positivity)).trans h2)
      · -- V(A₃) ≤ 1 - v
        have hdisj : Disjoint
            (Finset.univ.filter fun i : I n =>
              normWeight (w n) (b n) i < c_sm / (2 * x) ∧ normWeight (w n) (b n) i ≤ (c_sm / x) * coordS (fun j => |b n j|) i)
            (Finset.univ.filter fun i : I n => δ₀ * coordS (b n) i < normWeight (w n) (b n) i) := by
          rw [Finset.disjoint_left]
          intro i hi1 hi2
          have h1 := (Finset.mem_filter.mp hi1).2.2
          rw [hs_eq] at h1
          have h2 := (Finset.mem_filter.mp hi2).2
          have h3 : (c_sm / x) * coordS (b n) i ≤ δ₀ * coordS (b n) i :=
            mul_le_mul_of_nonneg_right hcx_lt_δ₀.le (Real.sqrt_nonneg _)
          linarith
        have hsum_le1 : ∑ i ∈ Finset.univ.filter (fun i : I n =>
              normWeight (w n) (b n) i < c_sm / (2 * x) ∧ normWeight (w n) (b n) i ≤ (c_sm / x) * coordS (fun j => |b n j|) i),
              (normWeight (w n) (b n) i) ^ 2 * |b n i| ^ 2 +
            ∑ i ∈ Finset.univ.filter (fun i : I n => δ₀ * coordS (b n) i < normWeight (w n) (b n) i),
              (normWeight (w n) (b n) i) ^ 2 * |b n i| ^ 2 ≤ 1 := by
          rw [← Finset.sum_union hdisj, ← hV_eq n]
          exact Finset.sum_le_univ_sum_of_nonneg fun i => by positivity
        have hv_tail := hφ_v (ψ m)
        simp_rw [sq_abs] at hsum_le1 ⊢
        linarith
    -- Take m → ∞ along φ ∘ ψ
    have hlim_lhs : Tendsto (fun m =>
        approxError conv (w (φ (ψ m))) (b (φ (ψ m)))
          (totalS (w (φ (ψ m))) (b (φ (ψ m))) + x * totalT (w (φ (ψ m))) (b (φ (ψ m)))))
        atTop (nhds (limitFactor conv * stdGaussianCDF (-x))) :=
      (hconv x).comp ((hφ_mono.comp hψ_mono).tendsto_atTop)
    have hlim_rhs : Tendsto (fun m =>
        Real.sqrt (Real.exp (∑ i ∈ Finset.univ.filter (fun i : I (φ (ψ m)) =>
            c_sm / (2 * x) ≤ normWeight (w (φ (ψ m))) (b (φ (ψ m))) i), |b (φ (ψ m)) i| ^ 2) - 1) +
          C_sm * Real.exp ((-1 + (1 - v) / 2 + 3 * η) * x ^ 2))
        atTop (nhds (0 + C_sm * Real.exp ((-1 + (1 - v) / 2 + 3 * η) * x ^ 2))) := by
      refine Tendsto.add ?_ tendsto_const_nhds
      have h1 : Tendsto (fun t : ℝ => Real.sqrt (Real.exp t - 1)) (nhds 0) (nhds (Real.sqrt (Real.exp 0 - 1))) :=
        (Continuous.continuousAt (by fun_prop)).tendsto
      simp only [Real.exp_zero, sub_self, Real.sqrt_zero] at h1
      exact h1.comp hA1_zero
    rw [zero_add] at hlim_rhs
    have hlim_le : limitFactor conv * stdGaussianCDF (-x) ≤
        C_sm * Real.exp ((-1 + (1 - v) / 2 + 3 * η) * x ^ 2) :=
      le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Filter.Eventually.of_forall hub_m)
    -- Contradict lower bound limitFactor conv * stdGaussianCDF (-x) ≥ (√(2π))⁻¹ exp(-(x+1)²/2)
    have hlf_ge1 : 1 ≤ limitFactor conv := by cases conv <;> norm_num [limitFactor]
    have hcdf_ge := stdGaussianCDF_neg_ge hx_pos.le
    have hlim_ge : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x + 1) ^ 2 / 2) ≤
        limitFactor conv * stdGaussianCDF (-x) := by
      calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x + 1) ^ 2 / 2)
          = 1 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x + 1) ^ 2 / 2)) := (one_mul _).symm
        _ ≤ limitFactor conv * stdGaussianCDF (-x) :=
            mul_le_mul hlf_ge1 hcdf_ge (by positivity) (by linarith)
    linarith [hx₀_gap x hx_ge_x₀, hlim_le, hlim_ge]

#print axioms smoothing_estimate
#print axioms tilted_lower_bound
#print axioms finite_parity_test
#print axioms moderate_deviations
#print axioms converse_under_infinitesimality

end PartialComposition.ProductLaw
end
