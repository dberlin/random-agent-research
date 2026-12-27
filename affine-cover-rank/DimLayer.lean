import Mathlib

/-!
# A discrete layer-cake inequality (integration step of Theorems 10 and 11)

For positive weights `w i` whose partial power sums satisfy
`∑_{w i ≤ u} (w i)^k ≤ C u^(k+1)` for every `u > 0`, we get
`∑_{w i ≤ t} (1 - (w i / t)^k) ≤ k C t`.
This is the discrete form of `∫_0^t k G(u) u^{-(k+1)} du ≤ k C t` in the paper, proved by
removing the largest weight.  It is used with `k = 1` (Theorem 10) and `k = 2` (Theorem 11).
-/

namespace AffineCoverRank.Dim
open Finset

/-- General form; `hk` is the scalar inequality `(k+1) β t^k ≤ k t^(k+1) + β^(k+1)`. -/
theorem layer_gen {ι : Type*} [DecidableEq ι] (k : ℕ)
    (hk : ∀ β t : ℝ, 0 < β → β ≤ t → ((k : ℝ) + 1) * β * t ^ k - β ^ (k + 1) ≤ k * t ^ (k + 1))
    (w : ι → ℝ) {C : ℝ} (hC : 0 ≤ C) (I : Finset ι) :
    (∀ i ∈ I, 0 < w i) →
    (∀ u, 0 < u → ∑ i ∈ I.filter (fun i => w i ≤ u), w i ^ k ≤ C * u ^ (k + 1)) →
    ∀ t, 0 < t → (∀ i ∈ I, w i ≤ t) → ∑ i ∈ I, (1 - w i ^ k / t ^ k) ≤ k * C * t := by
  induction I using Finset.strongInduction with
  | H I ih =>
  intro hpos hG t ht hle
  rcases I.eq_empty_or_nonempty with rfl | hne
  · simp only [sum_empty]; positivity
  obtain ⟨i0, hi0, hmax⟩ := exists_max_image I w hne
  set β := w i0 with hβdef
  have hβ : 0 < β := hpos i0 hi0
  have hβt : β ≤ t := hle i0 hi0
  have hβk : 0 < β ^ k := pow_pos hβ k
  have htk : 0 < t ^ k := pow_pos ht k
  let I' := I.filter fun i => w i < β
  have hss : I' ⊂ I := by
    refine ⟨filter_subset _ _, fun h => ?_⟩
    exact lt_irrefl _ (mem_filter.mp (h hi0)).2
  have h1 : ∑ i ∈ I', (1 - w i ^ k / β ^ k) ≤ k * C * β := by
    apply ih I' hss (fun i hi => hpos i (mem_filter.mp hi).1) _ β hβ
      (fun i hi => (mem_filter.mp hi).2.le)
    intro u hu
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ ?_) (hG u hu)
    · intro i hi
      rw [mem_filter] at hi ⊢
      exact ⟨(mem_filter.mp hi.1).1, hi.2⟩
    · intro i hi _
      exact pow_nonneg (hpos i (mem_filter.mp hi).1).le k
  have h2 : ∑ i ∈ I, (1 - w i ^ k / β ^ k) = ∑ i ∈ I', (1 - w i ^ k / β ^ k) := by
    symm
    apply sum_filter_of_ne
    intro i hi hne0
    refine lt_of_le_of_ne (hmax i hi) fun e => hne0 ?_
    rw [e, div_self hβk.ne', sub_self]
  have h3 : ∑ i ∈ I, w i ^ k ≤ C * β ^ (k + 1) := by
    have := hG β hβ
    rwa [filter_true_of_mem (fun i hi => hmax i hi)] at this
  have h4 : ∑ i ∈ I, (1 - w i ^ k / t ^ k) =
      ∑ i ∈ I, (1 - w i ^ k / β ^ k) + (∑ i ∈ I, w i ^ k) * (1 / β ^ k - 1 / t ^ k) := by
    rw [sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have h5 : 0 ≤ 1 / β ^ k - 1 / t ^ k := by
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le hβk (pow_le_pow_left₀ hβ.le hβt k)
  have h6 : (k : ℝ) * t - (((k : ℝ) + 1) * β - β ^ (k + 1) / t ^ k) =
      (k * t ^ (k + 1) - (((k : ℝ) + 1) * β * t ^ k - β ^ (k + 1))) / t ^ k := by
    field_simp
    ring
  have h7 : ((k : ℝ) + 1) * β - β ^ (k + 1) / t ^ k ≤ k * t := by
    rw [← sub_nonneg, h6]
    exact div_nonneg (by linarith [hk β t hβ hβt]) htk.le
  have h8 : C * β ^ (k + 1) * (1 / β ^ k - 1 / t ^ k) = C * (β - β ^ (k + 1) / t ^ k) := by
    rw [pow_succ]
    field_simp
  calc ∑ i ∈ I, (1 - w i ^ k / t ^ k)
      ≤ k * C * β + C * β ^ (k + 1) * (1 / β ^ k - 1 / t ^ k) := by
        rw [h4, h2]
        exact add_le_add h1 (mul_le_mul_of_nonneg_right h3 h5)
    _ = C * (((k : ℝ) + 1) * β - β ^ (k + 1) / t ^ k) := by rw [h8]; ring
    _ ≤ C * (k * t) := mul_le_mul_of_nonneg_left h7 hC
    _ = k * C * t := by ring

/-- Exponent one: `∑_{w ≤ u} w ≤ C u²` for all `u` gives `∑_{w ≤ t} (1 - w/t) ≤ C t`. -/
theorem layer_one {ι : Type*} [DecidableEq ι] (w : ι → ℝ) {C : ℝ} (hC : 0 ≤ C) (I : Finset ι)
    (hpos : ∀ i ∈ I, 0 < w i)
    (hG : ∀ u, 0 < u → ∑ i ∈ I.filter (fun i => w i ≤ u), w i ≤ C * u ^ 2)
    {t : ℝ} (ht : 0 < t) :
    ∑ i ∈ I.filter (fun i => w i ≤ t), (1 - w i / t) ≤ C * t := by
  have h := layer_gen 1 (fun β t _ _ => by norm_num; nlinarith [sq_nonneg (t - β)]) w hC
    (I.filter fun i => w i ≤ t) (fun i hi => hpos i (mem_filter.mp hi).1) (fun u hu => by
      simp only [pow_one]
      refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ ?_) (hG u hu)
      · intro i hi
        rw [mem_filter] at hi ⊢
        exact ⟨(mem_filter.mp hi.1).1, hi.2⟩
      · intro i hi _
        exact (hpos i (mem_filter.mp hi).1).le) t ht (fun i hi => (mem_filter.mp hi).2)
  simpa using h

/-- Exponent two: `∑_{w ≤ u} w² ≤ C u³` for all `u` gives `∑_{w ≤ t} (1 - w²/t²) ≤ 2 C t`. -/
theorem layer_two {ι : Type*} [DecidableEq ι] (w : ι → ℝ) {C : ℝ} (hC : 0 ≤ C) (I : Finset ι)
    (hpos : ∀ i ∈ I, 0 < w i)
    (hG : ∀ u, 0 < u → ∑ i ∈ I.filter (fun i => w i ≤ u), w i ^ 2 ≤ C * u ^ 3)
    {t : ℝ} (ht : 0 < t) :
    ∑ i ∈ I.filter (fun i => w i ≤ t), (1 - w i ^ 2 / t ^ 2) ≤ 2 * C * t := by
  have h := layer_gen 2 (fun β t hβ hβt => by
      norm_num
      nlinarith [mul_nonneg (sq_nonneg (t - β)) (by linarith : 0 ≤ 2 * t + β)]) w hC
    (I.filter fun i => w i ≤ t) (fun i hi => hpos i (mem_filter.mp hi).1) (fun u hu => by
      refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ ?_) (hG u hu)
      · intro i hi
        rw [mem_filter] at hi ⊢
        exact ⟨(mem_filter.mp hi.1).1, hi.2⟩
      · intro i hi _
        exact sq_nonneg _) t ht (fun i hi => (mem_filter.mp hi).2)
  simpa using h

end AffineCoverRank.Dim
