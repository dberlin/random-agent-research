module

public import MatchScale

@[expose] public section
noncomputable section
namespace SliceCore.LevelMatch
open Classical Finset Filter Topology

variable {r L : ℕ} {α : ℝ}

/-- Marks of a single table after choosing the scale for target rank q. -/
def rankMarks (r L D : ℕ) (α : ℝ) (q : ℕ) :=
  let n := rankSize r L D α q
  #(marks r (zeroSize α n) n L)

private theorem renormalize {x y q : ℝ} (hr : 2 ≤ r) (hy : y ≠ 0) :
    x / (y / r)^r * (y / q)^r = x / (q / r)^r := by
  have hr' : (r : ℝ) ≠ 0 := by positivity
  rw [← div_div_div_cancel_right₀ hr' y q, div_pow (y / r), ← mul_div_assoc,
    div_mul_cancel₀ _ (pow_ne_zero _ (div_ne_zero hy hr'))]

/-- The core price and the final rank are asymptotically equal. -/
theorem core_price_ratio (r D : ℕ) (hL : 0 < L) (hα : 0 < α) :
    Tendsto (fun q : ℕ =>
      let n := rankSize r L D α q
      ((budget r (zeroSize α n) n L + 1 : ℕ) : ℝ) / q) atTop (𝓝 1) := by
  have hn := rankSize_tendsto r D hL hα
  have h := ((core_scale r L hα).comp hn).mul (rankSize_ratio r D hL hα)
  rw [← mul_div_assoc, mul_one, div_self (by positivity)] at h
  apply h.congr'
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with q hq
  simp only [Function.comp_apply, ← mul_div_assoc,
    div_mul_cancel₀ _ (by positivity : (rankSize r L D α q : ℝ) ≠ 0)]

theorem rankMarks_limit (D : ℕ) (hr : 2 ≤ r) (hL : 0 < L) (hα : 0 < α) :
    Tendsto (fun q : ℕ => (rankMarks r L D α q : ℝ) / ((q : ℝ) / r)^r)
      atTop (𝓝 (coefficient r L α)) := by
  have h := ((core_limit hr hL hα).comp (rankSize_tendsto r D hL hα)).mul
    ((core_price_ratio r D hL hα).pow r)
  rw [one_pow, mul_one] at h
  exact h.congr fun q => renormalize hr (by positivity)

/-- Disjoint copies multiply the count, with no loss in the leading term. -/
theorem family_limit (D s : ℕ) (hr : 2 ≤ r) (hL : 0 < L) (hα : 0 < α) :
    Tendsto (fun q : ℕ => ((s * rankMarks r L D α q : ℕ) : ℝ) / ((q : ℝ) / r)^r)
      atTop (𝓝 (s * coefficient r L α)) := by
  simpa only [Nat.cast_mul, mul_div_assoc] using (rankMarks_limit D hr hL hα).const_mul (s : ℝ)

/-- For a strict cutoff the construction has rank q-1, but the normalization
still uses q, not q-1. -/
theorem cutoff_limit (D s : ℕ) (hr : 2 ≤ r) (hL : 0 < L) (hα : 0 < α) :
    Tendsto (fun q : ℕ => ((s * rankMarks r L D α (q-1) : ℕ) : ℝ) / ((q : ℝ) / r)^r)
      atTop (𝓝 (s * coefficient r L α)) := by
  have hpred : Tendsto (fun q : ℕ => ((q-1 : ℕ) : ℝ) / q) atTop (𝓝 1) := by
    have hi : Tendsto (fun q : ℕ => (q : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hi
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop 1] with q hq
    rw [Nat.cast_sub hq, Nat.cast_one, sub_div, div_self (by positivity), one_div]
  have h := ((family_limit D s hr hL hα).comp (tendsto_sub_atTop_nat 1)).mul (hpred.pow r)
  rw [one_pow, mul_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 1] with q hq
  simp only [Function.comp_apply]
  exact renormalize hr (Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hq).ne')

/-- A padded numerical instance: one gadget per zero group and per positive
requirement, and one isolated row per unit of padding. -/
def PaddedLevel (r L D v n t q : ℕ) : Prop :=
  0 < n ∧ 0 < v ∧ 0 < t ∧ max n v ≤ t^r ∧
  ∃ (P : Pack r n) (pad : ℕ), r + #(requirements L P) ≤ D ∧
    budget r v n L + 1 + (r + #(requirements L P)) * (r * (2*t-1) + 1) + pad = q ∧
    #(marks r v n L) = (∑ j ∈ Icc 1 (min r L),
      r.choose j * (L-1).choose (j-1) * n^j * v^(r-j)) ∧
    (∀ S : Selection r v n, S.Feasible L P → S.cost L ≤ budget r v n L →
      ∃ x ∈ marks r v n L, S.uncovered x) ∧
    (∀ x ∈ marks r v n L, ∃ S : Selection r v n, S.Feasible L P ∧
      S.cost L = budget r v n L ∧ ∀ y ∈ marks r v n L, S.uncovered y ↔ y = x)

theorem padded_level_theorem (hr : 2 ≤ r) (hL : 0 < L) (hα : 0 < α) :
    ∃ D : ℕ, ∀ᶠ q : ℕ in atTop,
      let n := rankSize r L D α q
      PaddedLevel r L D (zeroSize α n) n (rankSide r q) q := by
  obtain ⟨K,N,h⟩ := finite_level_theorem hr hL
  let D := r + (r+(L-1)-1).choose (L-1)*K
  refine ⟨D, ?_⟩
  filter_upwards [rank_capacity D hr hL hα,
    (rankSize_tendsto r D hL hα).eventually (eventually_ge_atTop N)] with q hc hq
  obtain ⟨hn,hv,ht,hs,hc⟩ := hc
  obtain ⟨P,_,hp,hP⟩ := h _ hq
  have hd : r + #(requirements L P) ≤ D := Nat.add_le_add_left hp _
  exact ⟨hn,hv,ht,hs,P,_,hd,Nat.add_sub_of_le (hc _ hd),hP _ hv⟩

/-- The same constant D works for all errors and all family sizes. Both
rank choices are available at every sufficiently large q. -/
theorem scaled_level_theorem (hr : 2 ≤ r) (hL : 0 < L) (hα : 0 < α) :
    ∃ D : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ q : ℕ in atTop,
      q-1 < q ∧ ∀ k : ℕ, k = q ∨ k = q-1 →
        let n := rankSize r L D α k
        let v := zeroSize α n
        PaddedLevel r L D v n (rankSide r k) k ∧
        ∀ s : ℕ, s * (coefficient r L α - ε) * ((q : ℝ) / r)^r ≤
          ((s * #(marks r v n L) : ℕ) : ℝ) := by
  obtain ⟨D,hD⟩ := padded_level_theorem hr hL hα
  refine ⟨D, fun ε hε => ?_⟩
  have hcut : Tendsto (fun q : ℕ => (rankMarks r L D α (q-1) : ℝ) / ((q : ℝ) / r)^r)
      atTop (𝓝 (coefficient r L α)) := by
    simpa only [one_mul, Nat.cast_one] using cutoff_limit D 1 hr hL hα
  have he := sub_lt_self (coefficient r L α) hε
  filter_upwards [eventually_gt_atTop 0, hD, (tendsto_sub_atTop_nat 1).eventually hD,
    (rankMarks_limit D hr hL hα).eventually (lt_mem_nhds he),
    hcut.eventually (lt_mem_nhds he)] with q hq h1 h2 h3 h4
  refine ⟨by omega, fun k hk => ?_⟩
  have h : coefficient r L α - ε < (rankMarks r L D α k : ℝ) / ((q : ℝ) / r)^r := by
    rcases hk with rfl | rfl
    · exact h3
    · exact h4
  refine ⟨by rcases hk with rfl | rfl; exact h1; exact h2, fun s => ?_⟩
  rw [Nat.cast_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((lt_div_iff₀ (by positivity)).mp h).le (by positivity)

#check core_price_ratio
#print axioms core_price_ratio
#check rankMarks_limit
#print axioms rankMarks_limit
#check family_limit
#print axioms family_limit
#check cutoff_limit
#print axioms cutoff_limit
#check PaddedLevel
#check padded_level_theorem
#print axioms padded_level_theorem
#check scaled_level_theorem
#print axioms scaled_level_theorem
end SliceCore.LevelMatch
