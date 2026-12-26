module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Order.Compact

@[expose] public section

open Filter Topology

namespace PachSelection

variable {J : Type*} [Fintype J] {p w : J → ℝ}

/-- The joint balancing objective of Theorem 2′. Real division gives value zero
when the total weight vanishes. -/
noncomputable def balancePhi (p w : J → ℝ) : ℝ :=
  (∏ j, w j ^ (2 * p j)) / ∑ j, w j

theorem balancePhi_eq_zero_of_sum_eq_zero (hz : ∑ j, w j = 0) :
    balancePhi p w = 0 := by
  rw [balancePhi, hz, div_zero]

theorem balancePhi_nonneg (p : J → ℝ) (hw : ∀ j, 0 ≤ w j) :
    0 ≤ balancePhi p w :=
  div_nonneg (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hw j) _)
    (Finset.sum_nonneg fun j _ => hw j)

/-- Each base is at most the total mass. Replacing all bases by this mass
bounds the numerator by its square, since the exponents sum to two. -/
theorem balancePhi_le_sum (hp : ∀ j, 0 < p j) (hs : ∑ j, p j = 1)
    (hw : ∀ j, 0 ≤ w j) : balancePhi p w ≤ ∑ j, w j := by
  have ht : 0 ≤ ∑ j, w j := Finset.sum_nonneg fun j _ => hw j
  rcases ht.eq_or_lt with hz | ht
  · rw [balancePhi_eq_zero_of_sum_eq_zero hz.symm, hz]
  apply (div_le_iff₀ ht).2
  calc
    (∏ j, w j ^ (2 * p j)) ≤ ∏ j, (∑ i, w i) ^ (2 * p j) := by
      classical
      suffices ∀ s : Finset J, (∏ j ∈ s, w j ^ (2 * p j)) ≤
          ∏ j ∈ s, (∑ i, w i) ^ (2 * p j) from this Finset.univ
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih =>
        rw [Finset.prod_insert hj, Finset.prod_insert hj]
        have hjt := Finset.single_le_sum (fun i _ => hw i) (Finset.mem_univ j)
        exact mul_le_mul (Real.rpow_le_rpow (hw j) hjt (mul_pos two_pos (hp j)).le) ih
          (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hw i) _) (Real.rpow_nonneg ht.le _)
    _ = (∑ j, w j) * ∑ j, w j := by
      rw [← Real.rpow_sum_of_pos ht, ← Finset.mul_sum, hs, mul_one, Real.rpow_two, sq]

/-- On every nonnegative feasible set the quotient is continuous, including
at zero total mass, where the sum itself squeezes it to zero. -/
theorem continuousOn_balancePhi (hp : ∀ j, 0 < p j) (hs : ∑ j, p j = 1)
    {K : Set (J → ℝ)} (hn : ∀ w ∈ K, ∀ j, 0 ≤ w j) :
    ContinuousOn (balancePhi p) K := by
  have hsum : Continuous (fun v : J → ℝ => ∑ j, v j) :=
    continuous_finsetSum _ fun j _ => continuous_apply j
  intro w _
  by_cases hz : ∑ j, w j = 0
  · have ht : Tendsto (fun v : J → ℝ => ∑ j, v j) (𝓝[K] w) (𝓝 0) := by
      rw [← hz]
      exact hsum.continuousWithinAt
    rw [ContinuousWithinAt, balancePhi_eq_zero_of_sum_eq_zero hz]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (eventually_mem_nhdsWithin.mono fun v hv => balancePhi_nonneg p (hn v hv))
      (eventually_mem_nhdsWithin.mono fun v hv => balancePhi_le_sum hp hs (hn v hv))
  · have hprod : Continuous (fun v : J → ℝ => ∏ j, v j ^ (2 * p j)) :=
      continuous_finsetProd _ fun j _ =>
        (continuous_apply j).rpow_const fun _ => Or.inr (mul_pos two_pos (hp j)).le
    exact (hprod.continuousAt.div hsum.continuousAt hz).continuousWithinAt

/-- A single zero coordinate kills the objective because its exponent is positive. -/
theorem balancePhi_pos_iff [Nonempty J] (hp : ∀ j, 0 < p j) (hw : ∀ j, 0 ≤ w j) :
    0 < balancePhi p w ↔ ∀ j, 0 < w j := by
  constructor
  · intro h j
    refine (hw j).lt_of_ne fun hj => h.ne' ?_
    have hz : w j ^ (2 * p j) = 0 := by
      rw [← hj, Real.zero_rpow (mul_pos two_pos (hp j)).ne']
    rw [balancePhi, Finset.prod_eq_zero (Finset.mem_univ j) hz, zero_div]
  · intro h
    exact div_pos (Finset.prod_pos fun j _ => Real.rpow_pos_of_pos (h j) _)
      (Finset.sum_pos (fun j _ => h j) Finset.univ_nonempty)

/-- Homogeneity holds even on the boundary, with no need to cancel the total mass. -/
theorem balancePhi_scale (hs : ∑ j, p j = 1) (hw : ∀ j, 0 ≤ w j)
    {c : ℝ} (hc : 0 < c) :
    balancePhi p (fun j => c * w j) = c * balancePhi p w := by
  unfold balancePhi
  simp_rw [Real.mul_rpow hc.le (hw _)]
  rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos hc, ← Finset.mul_sum, hs,
    mul_one, Real.rpow_two, sq, ← Finset.mul_sum, mul_assoc, mul_div_mul_left _ _ hc.ne',
    mul_div_assoc]

/-- A positive maximizer does not permit a feasible common increase of all weights. -/
theorem balancePhi_scale_le_one {K : Set (J → ℝ)} (hs : ∑ j, p j = 1)
    (hw : ∀ j, 0 ≤ w j) (hpos : 0 < balancePhi p w) (hmax : IsMaxOn (balancePhi p) K w)
    {c : ℝ} (hc : 0 < c) (hmem : (fun j => c * w j) ∈ K) : c ≤ 1 := by
  have h : balancePhi p (fun j => c * w j) ≤ balancePhi p w := hmax hmem
  rw [balancePhi_scale hs hw hc] at h
  exact (mul_le_mul_iff_left₀ hpos).mp (by simpa only [one_mul] using h)

/-- Existence and strict positivity for an arbitrary compact set of feasible weights. -/
theorem exists_balancePhi_max [Nonempty J] (hp : ∀ j, 0 < p j) (hs : ∑ j, p j = 1)
    {K : Set (J → ℝ)} (hK : IsCompact K) (hn : ∀ w ∈ K, ∀ j, 0 ≤ w j)
    (hpos : ∃ w ∈ K, ∀ j, 0 < w j) :
    ∃ w ∈ K, (∀ j, 0 < w j) ∧ 0 < balancePhi p w ∧ IsMaxOn (balancePhi p) K w := by
  obtain ⟨v, hv, hvpos⟩ := hpos
  obtain ⟨w, hw, hmax⟩ := hK.exists_isMaxOn ⟨v, hv⟩ (continuousOn_balancePhi hp hs hn)
  have h : 0 < balancePhi p w :=
    ((balancePhi_pos_iff hp (hn v hv)).2 hvpos).trans_le (hmax hv)
  exact ⟨w, hw, (balancePhi_pos_iff hp (hn w hw)).1 h, h, hmax⟩

/-- Maximize jointly over the original compact parameter space, retaining an
actual parameter witnessing the maximum and the obstruction to common scaling. -/
theorem exists_balancePhi_maxOn [Nonempty J] {X : Type*} [TopologicalSpace X]
    (hp : ∀ j, 0 < p j) (hs : ∑ j, p j = 1)
    {K : Set X} (hK : IsCompact K) {W : X → J → ℝ} (hW : ContinuousOn W K)
    (hn : ∀ x ∈ K, ∀ j, 0 ≤ W x j) (hpos : ∃ x ∈ K, ∀ j, 0 < W x j) :
    ∃ x ∈ K, (∀ j, 0 < W x j) ∧ 0 < balancePhi p (W x) ∧
      IsMaxOn (fun y => balancePhi p (W y)) K x ∧
      ∀ y ∈ K, ∀ c : ℝ, 0 < c → (∀ j, W y j = c * W x j) → c ≤ 1 := by
  obtain ⟨a, ha, hapos⟩ := hpos
  have him : ∀ w ∈ W '' K, ∀ j, 0 ≤ w j := by
    rintro _ ⟨x, hx, rfl⟩
    exact hn x hx
  obtain ⟨_, ⟨x, hx, rfl⟩, hxp, hφ, hm⟩ :=
    exists_balancePhi_max hp hs (hK.image_of_continuousOn hW) him
      ⟨W a, ⟨a, ha, rfl⟩, hapos⟩
  refine ⟨x, hx, hxp, hφ, ?_, ?_⟩
  · intro y hy
    exact hm (show W y ∈ W '' K from ⟨y, hy, rfl⟩)
  · intro y hy c hc hscale
    exact balancePhi_scale_le_one hs (hn x hx) hφ hm hc ⟨y, hy, funext hscale⟩

end PachSelection
