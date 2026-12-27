import EntropyHeadlines
import ColumnPotential

/-!
# Basic facts for the general form of the spectral entropy bound (Proposition 1)

* `parseval_bilin`: the bilinear Parseval identity for the unnormalized characters.
* `chi_inc`, `tr_eq_iff`, `tr_fiber_eq_cell`, `tr_fiber_card`: characters on a subspace, and the
  fibers of the dual map `tr (inc U)` (cosets of `perp U`, of size `2 ^ dim (perp U)`).
* `entropy_split`: `H(P) ≤ 1 + log₂ max(|A|,1) + (1 - P(A)) log₂ |S|` for a probability vector
  supported in `S` (the grouping step of Lemma 23, via Gibbs' inequality).
* `walsh_translate`, `spectralLaw_translate`, `spectralEntropy_translate`: translation does not
  change the spectral law.
* `sign_sq_sum`, `sign_walsh_sq_sum`, `sign_law`: for a sign label, `∑ ĝ² = 4^d` and the spectral
  law is `(walsh g / 2^d)²`.
-/

namespace AffineCoverRank.Flats
open Finset Real Matrix
noncomputable section

variable {d n m : ℕ}

/-- Bilinear Parseval identity. -/
lemma parseval_bilin (a b : Cube d → ℝ) :
    ∑ v, (∑ u, a u * chi u v) * (∑ u, b u * chi u v) = 2 ^ d * ∑ u, a u * b u := by
  have expand : ∀ v, (∑ u, a u * chi u v) * (∑ u, b u * chi u v) =
      ∑ u, ∑ u', a u * b u' * chi (u + u') v := by
    intro v
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun u' _ => ?_))
    rw [chi_add_left]; ring
  simp_rw [expand]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl (fun u _ => ?_)).trans (Finset.mul_sum _ _ _).symm
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_chi, add_eq_zero_iff_eq']
  simp [mul_comm]

lemma chi_inc (U : Space n) (ξ : Cube n) (s : Cube (dim U)) :
    chi ξ (inc U s) = chi (tr (inc U) ξ) s := by
  unfold chi
  rw [dot_tr]

lemma cube_add_eq_zero {k : ℕ} {a b : Cube k} : a + b = 0 ↔ a = b := add_eq_zero_iff_eq' a b

lemma tr_eq_iff (U : Space n) (ξ ξ' : Cube n) :
    tr (inc U) ξ = tr (inc U) ξ' ↔ ξ + ξ' ∈ perp U := by
  rw [perp, LinearMap.mem_ker, map_add, cube_add_eq_zero]

lemma tr_fiber_eq_cell (U : Space n) (ξ0 : Cube n) :
    (univ.filter fun ξ : Cube n => tr (inc U) ξ = tr (inc U) ξ0) = cell univ (perp U) ξ0 := by
  ext ξ
  rw [mem_filter, mem_cell, tr_eq_iff]

lemma tr_fiber_card (U : Space n) (γ : Cube (dim U)) :
    (univ.filter fun ξ : Cube n => tr (inc U) ξ = γ).card = 2 ^ dim (perp U) := by
  obtain ⟨ξ0, rfl⟩ := tr_surj _ (inc_inj U) γ
  rw [tr_fiber_eq_cell, cell_all]

/-- **Grouping bound.** For a probability vector `P` supported in `S` and any set `A`,
`H(P) ≤ 1 + log₂ max(|A|,1) + (1 - P(A)) log₂ |S|`. -/
theorem entropy_split {ι : Type*} [Fintype ι] (P : ι → ℝ) (hP : ∀ i, 0 ≤ P i)
    (h1 : ∑ i, P i = 1) (A S : Finset ι) (hS : ∀ i, P i ≠ 0 → i ∈ S) :
    ∑ i, P i * logb 2 (1 / P i) ≤
      1 + logb 2 (max (A.card : ℝ) 1) + (1 - ∑ i ∈ A, P i) * logb 2 S.card := by
  classical
  set a : ℝ := max (A.card : ℝ) 1 with ha_def
  have ha : 1 ≤ a := le_max_right _ _
  have hAa : (A.card : ℝ) ≤ a := le_max_left _ _
  have off : ∀ i ∉ S, P i = 0 := fun i hi => by
    by_contra h; exact hi (hS i h)
  have hSne : S.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have : ∑ i, P i = 0 := sum_eq_zero fun i _ => off i (by simp [h])
    linarith
  have hSpos : (0 : ℝ) < S.card := by exact_mod_cast hSne.card_pos
  have toS : ∀ F : ι → ℝ, ∑ i ∈ S, P i * F i = ∑ i, P i * F i := fun F =>
    sum_subset (subset_univ S) (fun i _ hi => by rw [off i hi, zero_mul])
  have hsumS : ∑ i ∈ S, P i = 1 := by
    have := toS (fun _ => 1); simp only [mul_one] at this; rw [this, h1]
  let q : ι → ℝ := fun i => if i ∈ A then 1 / (2 * a) else 1 / (2 * S.card)
  have hq : ∀ i ∈ S, 0 < q i := fun i _ => by
    simp only [q]; split_ifs <;> positivity
  have hq1 : ∑ i ∈ S, q i ≤ 1 := by
    have pt : ∀ i ∈ S, q i ≤ (if i ∈ A then 1 / (2 * a) else 0) + 1 / (2 * S.card) := by
      intro i _
      simp only [q]; split_ifs
      · have : (0 : ℝ) ≤ 1 / (2 * S.card) := by positivity
        linarith
      · simp
    refine (sum_le_sum pt).trans ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite_mem, sum_const, nsmul_eq_mul]
    have c1 : ((S ∩ A).card : ℝ) ≤ A.card := by exact_mod_cast card_le_card inter_subset_right
    have e2 : (S.card : ℝ) * (1 / (2 * S.card)) = 1 / 2 := by field_simp
    have e3 : ((S ∩ A).card : ℝ) * (1 / (2 * a)) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have g := gibbs S P q (fun i _ => hP i) hq hsumS hq1
  rw [toS (fun i => logb 2 (1 / P i)), toS (fun i => logb 2 (1 / q i))] at g
  have key : ∀ i, P i * logb 2 (1 / q i) = P i + (if i ∈ A then P i else 0) * logb 2 a +
      (P i - if i ∈ A then P i else 0) * logb 2 S.card := by
    intro i
    simp only [q]
    split_ifs
    · rw [one_div_one_div, logb_mul (by norm_num) (by positivity),
        logb_self_eq_one (by norm_num)]
      ring
    · rw [one_div_one_div, logb_mul (by norm_num) (by positivity),
        logb_self_eq_one (by norm_num)]
      ring
  simp_rw [key] at g
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, sum_sub_distrib, h1,
    sum_ite_mem, univ_inter] at g
  have hPA : ∑ i ∈ A, P i ≤ 1 := by
    rw [← h1]; exact sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun i _ _ => hP i)
  have hla : 0 ≤ logb 2 a := logb_nonneg (by norm_num) ha
  nlinarith

lemma walsh_translate (g : Cube d → ℝ) (t0 γ : Cube d) :
    walsh (fun t => g (t + t0)) γ = chi γ t0 * walsh g γ := by
  unfold walsh
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight t0) _ _ (fun t => ?_)
  simp only [Equiv.coe_addRight]
  rw [chi_add_right]
  have := chi_mul_self γ t0
  linear_combination (-(g (t + t0) * chi γ t)) * this

lemma walsh_sq_translate (g : Cube d → ℝ) (t0 γ : Cube d) :
    walsh (fun t => g (t + t0)) γ ^ 2 = walsh g γ ^ 2 := by
  rw [walsh_translate, mul_pow, sq (chi γ t0), chi_mul_self, one_mul]

lemma spectralLaw_translate (g : Cube d → ℝ) (t0 : Cube d) :
    spectralLaw (fun t => g (t + t0)) = spectralLaw g := by
  funext γ
  simp only [spectralLaw, walsh_sq_translate]

lemma spectralEntropy_translate (g : Cube d → ℝ) (t0 : Cube d) :
    spectralEntropy (fun t => g (t + t0)) = spectralEntropy g := by
  simp only [spectralEntropy, spectralLaw_translate]

lemma sign_sq_sum {g : Cube d → ℝ} (bit : ∀ z, g z = 1 ∨ g z = -1) :
    ∑ z, g z ^ 2 = 2 ^ d := by
  have : ∀ z, g z ^ 2 = 1 := fun z => by rcases bit z with h | h <;> rw [h] <;> norm_num
  simp_rw [this]
  rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
  exact card_cube

lemma sign_walsh_sq_sum {g : Cube d → ℝ} (bit : ∀ z, g z = 1 ∨ g z = -1) :
    ∑ u, walsh g u ^ 2 = 2 ^ d * 2 ^ d := by
  rw [parseval_walsh, sign_sq_sum bit]

lemma sign_law {g : Cube d → ℝ} (bit : ∀ z, g z = 1 ∨ g z = -1) (u : Cube d) :
    spectralLaw g u = (walsh g u / 2 ^ d) ^ 2 := by
  rw [spectralLaw, sign_walsh_sq_sum bit, div_pow, sq ((2 : ℝ) ^ d)]

lemma law_nonneg (g : Cube d → ℝ) (u : Cube d) : 0 ≤ spectralLaw g u :=
  div_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)

lemma sign_law_sum {g : Cube d → ℝ} (bit : ∀ z, g z = 1 ∨ g z = -1) :
    ∑ u, spectralLaw g u = 1 := by
  unfold spectralLaw
  rw [← sum_div, div_self]
  rw [sign_walsh_sq_sum bit]; positivity

end
end AffineCoverRank.Flats
