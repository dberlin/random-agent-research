module

public import PachPlusPermMoments

/-! # The two trimming probabilities of Theorem 2′

The probability in `permutation_tails` is just the fraction of permutations
of a *fixed* point of the uncentered cell. Integrating this bound with respect
to the own shift gives `theorem2_prime_trimming`; no averaging over the other
shifts or the matrix is needed. -/

@[expose] public section
namespace PachSelection.PlusPerm
open Finset Equiv Matrix WithLp Real MeasureTheory PlusCell
open scoped BigOperators
noncomputable section

/-- Uniform probability on a finite type. -/
def chance {Ω : Type*} [Fintype Ω] (A : Set Ω) : ℝ := 𝔼 x, A.indicator (1 : Ω → ℝ) x

private theorem cover {Ω J : Type*} [Fintype Ω] [Fintype J] {A : Set Ω} (B : J → Set Ω)
    (h : ∀ x ∈ A, ∃ j, x ∈ B j) : chance A ≤ ∑ j, chance (B j) := by
  unfold chance
  rw [← expect_sum_comm]
  apply expect_le_expect
  intro x _
  have hn (j : J) (_ : j ∈ univ) : 0 ≤ (B j).indicator (1 : Ω → ℝ) x :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) _
  by_cases hx : x ∈ A
  · obtain ⟨j, hj⟩ := h x hx
    refine le_trans ?_ (single_le_sum hn (mem_univ j))
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hj]
  · rw [Set.indicator_of_notMem hx]; exact sum_nonneg hn

variable {k : ℕ} {i : Fin (k+1)} {z : ShiftSpace i}
  {D : Matrix (Fin (k+1)) (Fin (k+1)) ℝ} {s : LightShifts (k+1)}

/-- Exact compatibility threshold `b² τ / d`. -/
def trimLevel (k : ℕ) := scale k ^ 2 * tau k / ((k : ℝ) + 1)

/-- Exact displacement threshold of Theorem 2′. -/
def eta (k : ℕ) := scale k * cutoff k * (3 + 8 * √(log ((k : ℝ) + 1))) / √((k : ℝ) + 1)

private def offset (k : ℕ) (c : ℝ) :=
  4 * c * ((k : ℝ) + 1) * √(log ((k : ℝ) + 1) / ((k : ℝ) + 1))

private theorem tail {f : Perm (Others i) → ℝ} {c u : ℝ}
    (hk : 1 ≤ k) (hc : 0 < c) (hf : SwapBound f c)
    (hu : (𝔼 σ, f σ) + offset k c ≤ u) :
    chance {σ | u < f σ} ≤ (((k : ℝ) + 1)^8)⁻¹ := by
  let d := (k : ℝ) + 1
  have hd : 1 ≤ d := by unfold d; simp
  have hd0 := zero_lt_one.trans_le hd
  have hn : 0 < (k : ℝ) := by exact_mod_cast hk
  have hlog := log_nonneg hd
  have hq := div_nonneg hlog hd0.le
  have ht : 0 ≤ offset k c := by unfold offset; positivity
  have hh := upper_tail hf hc (by rw [card_others]; exact hk) ht
  rw [card_others] at hh
  refine le_trans (expect_le_expect ?_) (hh.trans ?_)
  · intro σ _
    by_cases h : u < f σ
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hu.trans h.le)]
    · rw [Set.indicator_of_notMem h]; exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  · have he : (d^8)⁻¹ = exp (-(8 * log d)) := by
      rw [Real.exp_neg, show (8:ℝ) * log d = (8:ℕ) * log d by norm_num,
        exp_nat_mul, exp_log hd0]
    change exp (-((4*c*d*√(log d / d))^2) / (2*k*c^2)) ≤ (d^8)⁻¹
    rw [he, exp_le_exp, mul_pow, Real.sq_sqrt hq, neg_div, neg_le_neg_iff]
    field_simp
    have hkd : (k : ℝ) ≤ d := by unfold d; simp
    nlinarith [mul_le_mul_of_nonneg_right hkd hlog]

private theorem shift_offset (hk : 1 ≤ k) :
    scale k ^ 2 * cutoff k / ((k : ℝ) + 1)^2 + offset k (2 * radius k ^ 2) ≤ trimLevel k := by
  let d := (k : ℝ) + 1
  have hd : 0 < d := by unfold d; positivity
  have hn : 0 < (k : ℝ) := by exact_mod_cast hk
  have hL := zero_lt_one.trans_le (parameters hk).1
  have hkd : (k : ℝ) ≤ d := by unfold d; simp
  have h1 : scale k ^ 2 * cutoff k / d ^ 2 ≤ scale k ^ 2 * (cutoff k / k) / d := by
    rw [sq d, ← div_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) hn hkd) hd.le
  refine (add_le_add_left h1 _).trans_eq ?_
  unfold trimLevel tau offset radius d
  field_simp
  ring

/-- Both tails of a single compatibility coordinate, after paying for its nonzero mean. -/
theorem coord_tail (hk : 1 ≤ k) (hz : z ∈ cell i (scale k) (cutoff k))
    (hs : ∀ l, l ≠ i → s l ∈ cell l (scale k) (cutoff k)) (j : Fin (k+1)) :
    chance {σ | trimLevel k < |coord s j z σ|} ≤ 2 * (((k : ℝ) + 1)^8)⁻¹ := by
  obtain ⟨hm, hf⟩ := shift_moments hk hz hs j
  have hc : 0 < 2 * radius k ^ 2 := by have := radius_pos hk; positivity
  have hp := tail hk hc hf ((add_le_add_left ((le_abs_self _).trans hm) _).trans (shift_offset hk))
  have hneg : SwapBound (fun σ => -coord s j z σ) (2 * radius k ^ 2) := by
    intro σ p q
    rw [neg_sub_neg, norm_sub_rev]
    exact hf _ _ _
  have hn := tail (u := trimLevel k) hk hc hneg (by
    rw [expect_neg_distrib]
    exact (add_le_add_left ((neg_le_abs _).trans hm) _).trans (shift_offset hk))
  let B (b : Bool) := if b then {σ | trimLevel k < coord s j z σ}
    else {σ | trimLevel k < -coord s j z σ}
  refine (cover B ?_).trans ?_
  · intro σ h
    change trimLevel k < |coord s j z σ| at h
    rcases lt_abs.mp h with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  · rw [Fintype.sum_bool, two_mul]
    exact add_le_add hp hn

/-- Conditional bound for the finite union of all `d` coordinate failures. -/
theorem trim_tail (hk : 1 ≤ k) (hz : z ∈ cell i (scale k) (cutoff k))
    (hs : ∀ l, l ≠ i → s l ∈ cell l (scale k) (cutoff k)) :
    chance {σ | permute z σ ∉ trim i (scale k) (cutoff k) (trimLevel k) s} ≤
      2 * (((k : ℝ) + 1)^7)⁻¹ := by
  let B := fun j => {σ | trimLevel k < |coord s j z σ|}
  refine (cover B ?_).trans ((sum_le_sum (fun j _ => coord_tail hk hz hs j)).trans_eq ?_)
  · intro σ h
    have hmem : permute z σ ∈ cell i (scale k) (cutoff k) := by
      change z ∈ (fun w : ShiftSpace i => toLp 2 (fun j => w (σ j))) ⁻¹' cell i (scale k) (cutoff k)
      rwa [preimage_cell σ]
    have hh : ¬lightTrim (trimLevel k) (lightPad i (permute z σ)) s := fun t => h ⟨hmem, t⟩
    simpa only [B, Set.mem_ofPred_eq, coord, lightTrim, not_forall, not_le] using hh
  · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    field_simp

/-- Conditional bounds for one fixed `z`, with no concentration assumptions. -/
theorem permutation_tails (hk : 1 ≤ k) (hz : z ∈ cell i (scale k) (cutoff k))
    (hs : ∀ l, l ≠ i → s l ∈ cell l (scale k) (cutoff k))
    (hD : ∀ l, l ≠ i → ‖toLp 2 (D l)‖ = 1) :
    chance {σ | permute z σ ∉ trim i (scale k) (cutoff k) (trimLevel k) s} ≤
      2 * (((k : ℝ) + 1)^7)⁻¹ ∧
    chance {σ | eta k < ‖lightRows D i (permute z σ)‖} ≤ (((k : ℝ) + 1)^8)⁻¹ := by
  refine ⟨trim_tail hk hz hs, tail hk (mul_pos two_pos (radius_pos hk))
    (row_moments hk hz hD).2.2.1 ((add_le_add_left (mean_row_norm hk hz hD) _).trans_eq ?_)⟩
  unfold offset radius eta
  rw [Real.sqrt_div (Real.log_nonneg (by simp))]
  field_simp
  ring

/-- Transfer a uniform permutation bound by integrating the finite average against
`cond volume K`. This only uses the verified invariance of that very cell. -/
theorem remove_permutation (hk : 1 ≤ k) {A : Set (ShiftSpace i)} (hA : MeasurableSet A)
    {u : ℝ} (h : ∀ z ∈ cell i (scale k) (cutoff k), chance {σ | permute z σ ∈ A} ≤ u) :
    (ProbabilityTheory.cond volume (cell i (scale k) (cutoff k))).real A ≤ u := by
  let K := cell i (scale k) (cutoff k)
  let μ := ProbabilityTheory.cond volume K
  have : IsProbabilityMeasure μ := (theorem2_prime_cell hk i).2.2.2.2
  let T := fun σ : Perm (Others i) => (fun z : ShiftSpace i => permute z σ) ⁻¹' A
  have hp (σ : Perm (Others i)) : MeasurePreserving (fun z : ShiftSpace i => permute z σ) μ μ :=
    preserving_cond σ _ _
  have hm (σ) : MeasurableSet (T σ) := hA.preimage (hp σ).measurable
  let f := fun σ => (T σ).indicator (1 : ShiftSpace i → ℝ)
  have hi (σ) (_ : σ ∈ univ) : Integrable (f σ) μ := (integrable_const _).indicator (hm σ)
  have he (σ) : (∫ z, f σ z ∂μ) = μ.real A :=
    (integral_indicator_one (hm σ)).trans ((hp σ).measureReal_preimage hA.nullMeasurableSet)
  have hsupp : ∀ᵐ z ∂μ, z ∈ K := ProbabilityTheory.ae_cond_mem (compact _ _ _).measurableSet
  let n := (Fintype.card (Perm (Others i)) : ℝ)
  calc
    _ = ∫ z, (∑ σ, f σ z) / n ∂μ := by
      rw [integral_div, integral_finsetSum univ hi]
      change μ.real A = (∑ σ, ∫ z, f σ z ∂μ) / (Fintype.card (Perm (Others i)) : ℝ)
      rw [← Fintype.expect_eq_sum_div_card]
      simp only [he, Fintype.expect_const]
    _ ≤ ∫ _z, u ∂μ := by
      refine integral_mono_ae ((integrable_finsetSum univ hi).div_const _) (integrable_const _) ?_
      filter_upwards [hsupp] with z hz
      have hh := h z hz
      rw [chance, Fintype.expect_eq_sum_div_card] at hh
      convert hh using 1
      congr 1
    _ = _ := by simp

/-- The two unconditional own-shift tails with the paper's `K_i`, `H_i`, `τ`, `η`,
for every fixed choice of the other shifts and unit rows. -/
theorem theorem2_prime_trimming (hk : 1 ≤ k)
    (hs : ∀ l, l ≠ i → s l ∈ cell l (scale k) (cutoff k))
    (hD : ∀ l, l ≠ i → ‖toLp 2 (D l)‖ = 1) :
    let μ := ProbabilityTheory.cond volume (cell i (scale k) (cutoff k))
    μ.real {z | z ∉ trim i (scale k) (cutoff k) (trimLevel k) s} ≤
      2 * (((k : ℝ) + 1)^7)⁻¹ ∧
    μ.real {z | eta k < ‖lightRows D i z‖} ≤ (((k : ℝ) + 1)^8)⁻¹ := by
  obtain ⟨hL, ht, hb⟩ := parameters hk
  have hc : 0 ≤ trimLevel k := by unfold trimLevel; positivity
  have hm := (trim_geometry i hb.le hL hc s).1.measurableSet
  have hx := (lightRows D i).continuous_of_finiteDimensional.norm.measurable
  exact ⟨remove_permutation hk hm.compl (fun _ hz => trim_tail hk hz hs),
    remove_permutation hk (measurableSet_lt measurable_const hx)
      (fun _ hz => (permutation_tails hk hz hs hD).2)⟩

#check permutation_tails
#check theorem2_prime_trimming
#print axioms coord_tail
#print axioms trim_tail
#print axioms permutation_tails
#print axioms remove_permutation
#print axioms theorem2_prime_trimming

end
end PachSelection.PlusPerm
