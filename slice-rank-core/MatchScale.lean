module

public import LevelMatchLimit

@[expose] public section
noncomputable section
namespace SliceCore.LevelMatch
open Finset Filter Topology

variable {r L : ℕ} {α : ℝ}

theorem side_envelope (r q : ℕ) : 0 < q.sqrt+1 ∧ q ≤ (q.sqrt+1)^(max 2 r) := by
  refine ⟨Nat.succ_pos _,?_⟩
  apply le_trans _ (pow_le_pow_right₀ (Nat.succ_pos _) (le_max_left 2 r))
  rw [pow_two]
  exact (Nat.lt_succ_sqrt q).le

theorem side_exists (r q : ℕ) : ∃ t : ℕ, 0 < t ∧ q ≤ t^(max 2 r) :=
  ⟨_, side_envelope r q⟩

/-- Use the least positive common side with room for q matching edges. -/
def rankSide (r q : ℕ) := Nat.find (side_exists r q)

theorem rankSide_spec (hr : 2 ≤ r) (q : ℕ) :
    0 < rankSide r q ∧ q ≤ rankSide r q ^ r ∧ (rankSide r q - 1)^r < q ∨ q = 0 := by
  by_cases hz : q = 0
  · exact Or.inr hz
  have h : 0 < rankSide r q ∧ q ≤ rankSide r q ^ (max 2 r) := Nat.find_spec (side_exists r q)
  rw [max_eq_right hr] at h
  refine Or.inl ⟨h.1,h.2,?_⟩
  by_contra! bad
  have pos : 0 < rankSide r q - 1 := by
    by_contra! le
    rw [Nat.eq_zero_of_le_zero le,zero_pow (by omega : r ≠ 0)] at bad
    omega
  have lt : rankSide r q ≤ rankSide r q - 1 :=
    Nat.find_min' (side_exists r q) ⟨pos, by rwa [max_eq_right hr]⟩
  omega

/-- Allow for the last singleton and at most D gadgets. Not subtracting one
inside the guard price makes this an upper bound even before rounding. -/
def reserve (r D q : ℕ) := D * (r * (2 * rankSide r q) + 1) + 1

def unrounded (r L D : ℕ) (α : ℝ) (q : ℕ) :=
  ((q : ℝ) - reserve r D q) / (L + r * α)

def rankSize (r L D : ℕ) (α : ℝ) (q : ℕ) := ⌊unrounded r L D α q⌋₊

private theorem inv_rank_tendsto :
    Tendsto (fun q : ℕ => (q : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

private theorem side_ratio (r : ℕ) :
    Tendsto (fun q : ℕ => (rankSide r q : ℝ) / q) atTop (𝓝 0) := by
  have hs : Tendsto Nat.sqrt atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop (k*k)] with q hq
    exact Nat.le_sqrt.mpr hq
  have h : Tendsto (fun q : ℕ => (q.sqrt : ℝ) / q) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (inv_rank_tendsto.comp hs) (.of_forall fun q => by positivity) ?_
    filter_upwards [eventually_gt_atTop 0, hs.eventually (eventually_gt_atTop 0)] with q hq hk
    change (q.sqrt : ℝ) / q ≤ (q.sqrt : ℝ)⁻¹
    rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast Nat.sqrt_le q
  have upper : Tendsto (fun q : ℕ => ((q.sqrt+1 : ℕ) : ℝ) / q) atTop (𝓝 0) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_div, one_div, add_zero] using h.add inv_rank_tendsto
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
    (.of_forall fun q => by positivity)
  refine .of_forall fun q => div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
  exact Nat.find_min' (side_exists r q) (side_envelope r q)

theorem reserve_ratio (r D : ℕ) :
    Tendsto (fun q : ℕ => (reserve r D q : ℝ) / q) atTop (𝓝 0) := by
  have h := (((((side_ratio r).const_mul 2).const_mul (r : ℝ)).add inv_rank_tendsto).const_mul
    (D : ℝ)).add inv_rank_tendsto
  simpa only [reserve, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat,
    add_div, mul_div_assoc, one_div, mul_zero, add_zero] using h

private theorem unrounded_ratio (r L D : ℕ) (α : ℝ) :
    Tendsto (fun q : ℕ => unrounded r L D α q / q) atTop (𝓝 (1 / (L + r * α))) := by
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub (reserve_ratio r D)).div_const
    ((L : ℝ) + r * α)
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with q hq
  rw [unrounded, div_right_comm, sub_div (q : ℝ), div_self (by positivity : (q : ℝ) ≠ 0)]

private theorem unrounded_tendsto (r D : ℕ) (hL : 0 < L) (hα : 0 < α) :
    Tendsto (unrounded r L D α) atTop atTop := by
  have h := (unrounded_ratio r L D α).pos_mul_atTop (by positivity)
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with q hq
  exact div_mul_cancel₀ _ (by positivity)

theorem rankSize_tendsto (r D : ℕ) (hL : 0 < L) (hα : 0 < α) :
    Tendsto (rankSize r L D α) atTop atTop :=
  tendsto_nat_floor_atTop.comp (unrounded_tendsto r D hL hα)

theorem rankSize_ratio (r D : ℕ) (hL : 0 < L) (hα : 0 < α) :
    Tendsto (fun q : ℕ => (rankSize r L D α q : ℝ) / q) atTop (𝓝 (1 / (L + r * α))) := by
  have hu := unrounded_tendsto r D hL hα
  have h := (tendsto_nat_floor_div_atTop.comp hu).mul (unrounded_ratio r L D α)
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [hu.eventually (eventually_gt_atTop 0)] with q hq
  change (rankSize r L D α q : ℝ) / unrounded r L D α q * (unrounded r L D α q / q) = _
  rw [← mul_div_assoc, div_mul_cancel₀ _ hq.ne']

theorem side_sublinear (r D : ℕ) (hL : 0 < L) (hα : 0 < α) :
    Tendsto (fun q : ℕ => (rankSide r q : ℝ) / rankSize r L D α q) atTop (𝓝 0) := by
  have h := (side_ratio r).div (rankSize_ratio r D hL hα) (by positivity)
  rw [zero_div] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with q hq
  exact div_div_div_cancel_right₀ (by positivity : (q : ℝ) ≠ 0) _ _

/-- The maximum possible number of gadgets can be reserved before the
actual pack is chosen. Any unused part of this allowance becomes padding. -/
theorem rank_capacity (D : ℕ) (hr : 2 ≤ r) (hL : 0 < L) (hα : 0 < α) :
    ∀ᶠ q : ℕ in atTop,
      let n := rankSize r L D α q
      let v := zeroSize α n
      let t := rankSide r q
      0 < n ∧ 0 < v ∧ 0 < t ∧ max n v ≤ t^r ∧
      ∀ d ≤ D, budget r v n L + 1 + d * (r * (2*t-1) + 1) ≤ q := by
  have hn := rankSize_tendsto r D hL hα
  have hv := (tendsto_nat_floor_mul_atTop α hα).comp hn
  filter_upwards [hn.eventually (eventually_gt_atTop 0), hv.eventually (eventually_gt_atTop 0),
    (unrounded_tendsto r D hL hα).eventually (eventually_ge_atTop 0)] with q hnq hvq huq
  let n := rankSize r L D α q
  let v := zeroSize α n
  let t := rankSide r q
  have ht : 1 ≤ t := (Nat.find_spec (side_exists r q)).1
  have hb : budget r v n L + reserve r D q ≤ q := by
    have he : (n : ℝ) ≤ ((q : ℝ) - reserve r D q) / (L + r * α) := Nat.floor_le huq
    have hu := (le_div_iff₀ (by positivity)).mp he
    have hz : ((v - 1 : ℕ) : ℝ) ≤ α * n :=
      (Nat.cast_le.mpr (Nat.sub_le v 1)).trans (Nat.floor_le (by positivity))
    have h : (r : ℝ) * ((v - 1 : ℕ) : ℝ) + L * n + reserve r D q ≤ (q : ℝ) := by
      linarith only [hu, mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α := ℝ) r)]
    unfold budget
    exact_mod_cast h
  refine ⟨hnq,hvq,ht,?_,?_⟩
  · have hq : q ≤ t^r := by
      have h : q ≤ t^(max 2 r) := (Nat.find_spec (side_exists r q)).2
      rwa [max_eq_right hr] at h
    apply le_trans _ hq
    have h₁ : n ≤ L*n := Nat.le_mul_of_pos_left _ hL
    have h₂ : v-1 ≤ r*(v-1) := Nat.le_mul_of_pos_left _ (by omega)
    unfold budget reserve at hb
    change max n v ≤ q
    omega
  · intro d hd
    have h : d * (r * (2*t-1) + 1) ≤ D * (r * (2*t) + 1) :=
      Nat.mul_le_mul hd (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _)
    change budget r v n L + (D * (r * (2*t) + 1) + 1) ≤ q at hb
    change budget r v n L + 1 + d * (r * (2*t-1) + 1) ≤ q
    omega

#check rankSide_spec
#print axioms rankSide_spec
#check rankSize_tendsto
#print axioms rankSize_tendsto
#check rankSize_ratio
#print axioms rankSize_ratio
#check side_sublinear
#print axioms side_sublinear
#check rank_capacity
#print axioms rank_capacity
end SliceCore.LevelMatch
