module

public import Mathlib

/-! A single perturbation for all exceptional edges assigned to a box corner. -/

@[expose] public section

namespace Illumination

open Finset Filter Topology

variable {d : ℕ} {ι : Type*}

/-- Evaluation of a row centered at `p`, at the point `x`. -/
noncomputable def centeredEval (c p x : Fin d → ℝ) : ℝ := ∑ i, c i * (x i - p i)

private theorem eventually_keep_positive {κ : Type*} [Finite κ] (f : κ → ℝ → ℝ)
    (hc : ∀ k, Continuous (f k)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ k, 0 < f k 0 → 0 < f k t := by
  refine eventually_all.mpr fun k => ?_
  by_cases hk : 0 < f k 0
  · have h := continuousAt_const.eventually_lt (hc k).continuousAt hk
    exact (h.filter_mono nhdsWithin_le_nhds).mono fun _ ht _ => ht
  · exact Eventually.of_forall fun _ h => (hk h).elim

/-- The other row of a requested pair has strictly negative total signed slope
on the entire request set, not just on the edge that produced the request. -/
private theorem requested_slope_neg (a b p σ : Fin d → ℝ) (J : Finset (Fin d))
    (ha : ∀ j, |a j| ≤ 1) (hminor : ∀ i j, i ≠ j → |a i * b j - a j * b i| ≤ 1)
    (hσ : ∀ j, |σ j| = 1) (hmid : ∀ j ∈ J, centeredEval a p σ - a j * σ j ≤ 1)
    (hA : centeredEval a p σ = 2) (i : Fin d) (hi : i ∈ J)
    (hai : a i * σ i = 1) (hbi : b i * σ i = -1) :
    ∑ j ∈ J, b j * σ j < 0 := by
  refine sum_neg' ?_ ⟨i, hi, by rw [hbi]; norm_num⟩
  intro j hj
  by_cases hij : i = j
  · rw [← hij, hbi]; norm_num
  have haj : a j * σ j = 1 := by
    have hle : a j * σ j ≤ 1 := (le_abs_self _).trans (by
      rw [abs_mul, hσ j, mul_one]; exact ha j)
    linarith only [hle, hmid j hj, hA]
  have h : 1 + b j * σ j ≤ 1 := calc
    _ = (a i * σ i) * (b j * σ j) - (a j * σ j) * (b i * σ i) := by
      rw [hai, haj, hbi]; ring
    _ = (a i * b j - a j * b i) * σ i * σ j := by ring
    _ ≤ |(a i * b j - a j * b i) * σ i * σ j| := le_abs_self _
    _ ≤ 1 := by rw [abs_mul, abs_mul, hσ i, hσ j, mul_one, mul_one]; exact hminor i j hij
  linarith only [h]

/-- Simultaneous repair at a corner. Index both orientations of each extra row
in `ι` to preserve all strict signs. The center may be on the box boundary.
Only the coordinates in `J` need to differ from their centered values. -/
theorem simultaneous_tie_repair [Finite ι] (a : ι → Fin d → ℝ) (p σ : Fin d → ℝ)
    (J : Finset (Fin d)) (ha : ∀ r i, |a r i| ≤ 1)
    (hminor : ∀ r s i j, i ≠ j → |a r i * a s j - a r j * a s i| ≤ 1)
    (hσ : ∀ i, |σ i| = 1) (hp : ∀ i, |p i| ≤ 1)
    (hJ : ∀ i ∈ J, σ i ≠ p i)
    (hmid : ∀ j ∈ J, ∀ r, centeredEval (a r) p σ - a r j * σ j ≤ 1) :
    ∃ v : Fin d → ℝ, (∀ i, 0 < σ i * v i) ∧
      (∀ r, 0 < centeredEval (a r) p σ → 0 < ∑ i, a r i * v i) ∧
      ∀ b, centeredEval (a b) p σ = 0 →
        (∃ i ∈ J, ∃ r, centeredEval (a r) p σ = 2 ∧ a r i * σ i = 1 ∧ a b i * σ i = -1) →
        0 < ∑ i, a b i * v i := by
  have hsquare (i) : σ i * σ i = 1 := mul_self_eq_one_iff.mpr (eq_or_eq_neg_of_abs_eq (hσ i))
  have hbase (i) : 0 ≤ σ i * (σ i - p i) := by
    rw [mul_sub, hsquare, sub_nonneg]
    exact (le_abs_self _).trans (by rw [abs_mul, hσ i, one_mul]; exact hp i)
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  -- Move all requested coordinates at the same rate, preserving strict signs.
  let u (t : ℝ) (i : Fin d) := σ i - p i - t * (if i ∈ J then σ i else 0)
  have hc := eventually_keep_positive (fun i t => σ i * u t i) (by intro i; unfold u; fun_prop)
  have hr := eventually_keep_positive (fun r t => ∑ i, a r i * u t i)
    (by intro r; unfold u; fun_prop)
  obtain ⟨ε, hε, hεc, hεr⟩ := (hpos.and (hc.and hr)).exists
  have hu (i) : 0 ≤ σ i * u ε i := by
    by_cases hi : i ∈ J
    · have hne : σ i ≠ 0 := by intro he; simpa [he] using hσ i
      have hgt := (hbase i).lt_of_ne (Ne.symm (mul_ne_zero hne (sub_ne_zero.mpr (hJ i hi))))
      exact (hεc i (by simpa [u] using hgt)).le
    · simpa [u, hi] using hbase i
  have shift (b) : ∑ i, a b i * u ε i =
      centeredEval (a b) p σ - ε * ∑ i ∈ J, a b i * σ i := by
    have he : ∑ i, a b i * (ε * (if i ∈ J then σ i else 0)) = ε * ∑ i ∈ J, a b i * σ i := by
      rw [← sum_subset (subset_univ J) (fun i _ hi => by simp [hi]), mul_sum]
      exact sum_congr rfl fun i hi => by rw [ite_eq_left hi, mul_left_comm]
    simp only [u, mul_sub, sum_sub_distrib, centeredEval, he]
  -- Now make even the zero coordinates strict, without losing any repaired row.
  let v (t : ℝ) (i : Fin d) := u ε i + t * σ i
  have hv := eventually_keep_positive (fun r t => ∑ i, a r i * v t i)
    (by intro r; unfold v; fun_prop)
  obtain ⟨η, hη, hηr⟩ := (hpos.and hv).exists
  have keep (r) (h : 0 < ∑ i, a r i * u ε i) : 0 < ∑ i, a r i * v η i :=
    hηr r (by simpa [v] using h)
  refine ⟨v η, ?_, ?_, ?_⟩
  · intro i
    unfold v
    rw [mul_add, mul_left_comm (σ i) η, hsquare, mul_one]
    exact add_pos_of_nonneg_of_pos (hu i) hη
  · intro r h
    exact keep r (hεr r (by simpa [u, centeredEval] using h))
  · rintro b hb ⟨i, hi, r, hr₂, hri, hbi⟩
    have hneg := requested_slope_neg (a r) (a b) p σ J (ha r) (hminor r b) hσ
      (fun j hj => hmid j hj r) hr₂ i hi hri hbi
    apply keep
    rw [shift, hb, sub_pos]
    exact mul_neg_of_pos_of_neg hε hneg

end Illumination
