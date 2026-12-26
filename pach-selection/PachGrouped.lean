module

public import Mathlib

@[expose] public section

namespace PachSelection

open Filter Topology

/-- Eliminate a pair along the single ray `v = u * t` when the constant term is positive. -/
theorem grouped_elimination_of_pos {P : ℝ → ℝ → ℝ} {a b c t L : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) (ht : 0 < t)
    (hcap : ∀ u : ℝ, 0 < u → L * u ≤ P u (u * t))
    (hgrowth : ∀ u : ℝ, 0 < u → P u (u * t) ≤ (a + b * u) * Real.exp (c * (u * t) / a)) :
    L ≤ (b + c) * Real.exp t := by
  -- Let S decrease to b + c from above, so the test point also works when b + c = 0.
  have hlim : ContinuousWithinAt (fun S : ℝ => S * Real.exp t) (Set.Ioi (b + c)) (b + c) := by
    fun_prop
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with S hbc
  change b + c < S at hbc
  have hS := lt_of_le_of_lt (add_nonneg hb hc) hbc
  let u := a / (S * t)
  have hu : 0 < u := div_pos ha (mul_pos hS ht)
  have hau : u * (S * t) = a := div_mul_cancel₀ a (mul_pos hS ht).ne'
  have harg : c * (u * t) / a = c / S := by
    rw [div_eq_div_iff ha.ne' hS.ne', ← hau]
    ring
  have hlin : S * t + b ≤ S * Real.exp (t - c / S) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hS.le)
    rw [mul_add, mul_sub, mul_div_cancel₀ _ hS.ne', mul_one]
    linarith only [hbc]
  apply (mul_le_mul_iff_right₀ hu).mp
  calc
    u * L = L * u := mul_comm _ _
    _ ≤ P u (u * t) := hcap u hu
    _ ≤ (a + b * u) * Real.exp (c * (u * t) / a) := hgrowth u hu
    _ = u * (S * t + b) * Real.exp (c / S) := by rw [harg, ← hau]; ring
    _ ≤ u * (S * Real.exp (t - c / S)) * Real.exp (c / S) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlin hu.le) (Real.exp_pos _).le
    _ = u * (S * Real.exp t) := by
      rw [mul_assoc, mul_assoc, ← Real.exp_add, sub_add_cancel]

/-- For `0 < t ≤ 1`, a right-hand slope replaces the growth bound at zero constant term. -/
theorem grouped_elimination {P : ℝ → ℝ → ℝ} {a b c t L : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (ht : 0 < t) (ht₁ : t ≤ 1)
    (hcap : ∀ u : ℝ, 0 < u → L * u ≤ P u (u * t))
    (hgrowth : 0 < a → ∀ u : ℝ, 0 < u → P u (u * t) ≤ (a + b * u) * Real.exp (c * (u * t) / a))
    (hslope : a = 0 → Tendsto (fun u : ℝ => P u (u * t) / u) (𝓝[>] 0) (𝓝 (b + t * c))) :
    L ≤ (b + c) * Real.exp t := by
  rcases ha.eq_or_lt with ha | ha
  · calc
      L ≤ b + t * c := by
        apply ge_of_tendsto (hslope ha.symm)
        filter_upwards [self_mem_nhdsWithin] with u hu
        exact (le_div_iff₀ hu).mpr (hcap u hu)
      _ ≤ b + c := add_le_add_right (mul_le_of_le_one_left hc ht₁) _
      _ ≤ (b + c) * Real.exp t :=
        le_mul_of_one_le_right (add_nonneg hb hc) (Real.one_le_exp ht.le)
  · exact grouped_elimination_of_pos ha hb hc ht hcap (hgrowth ha)

/-- The rank-one pair elimination bound of §7.2 for a positive constant term.
Only the two pointwise bounds are needed; the exponent `β` may even exceed one. -/
theorem pair_elimination {P : ℝ → ℝ → ℝ} {a b c β L : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hβ : 0 ≤ β)
    (hcap : ∀ u v : ℝ, 0 < u → 0 < v → L * u ^ (1 - β) * v ^ β ≤ P u v)
    (hgrowth : ∀ u v : ℝ, 0 < u → 0 < v → P u v ≤ (a + b * u) * Real.exp (c * v / a)) :
    L * Real.exp (-(β * (1 - Real.log β))) ≤ b + c := by
  have hpow : β ^ β = Real.exp (Real.log β * β) := by
    rcases hβ.eq_or_lt with h | h
    · simp [← h]
    · exact Real.rpow_def_of_pos h _
  rw [show -(β * (1 - Real.log β)) = Real.log β * β - β by ring, Real.exp_sub,
    ← hpow, ← mul_div_assoc, div_le_iff₀ (Real.exp_pos _)]
  -- Approach β from above to include β = 0 without testing on an axis.
  have hf : Continuous (fun t : ℝ => L * t ^ β) :=
    continuous_const.mul (continuous_id.rpow_const fun _ => Or.inr hβ)
  have hg : Continuous (fun t : ℝ => (b + c) * Real.exp t) := by fun_prop
  apply le_of_tendsto_of_tendsto
    ((hf.tendsto β).mono_left (nhdsWithin_le_nhds (s := Set.Ioi β)))
    ((hg.tendsto β).mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := lt_of_le_of_lt hβ ht
  refine grouped_elimination_of_pos (P := P) ha hb hc ht' ?_
    (fun u hu => hgrowth u (u * t) hu (mul_pos hu ht'))
  intro u hu
  calc
    L * t ^ β * u = L * (u ^ (1 - β) * u ^ β) * t ^ β := by
      rw [← Real.rpow_add hu, sub_add_cancel, Real.rpow_one]
      ring
    _ = L * u ^ (1 - β) * (u * t) ^ β := by rw [Real.mul_rpow hu.le ht'.le]; ring
    _ ≤ P u (u * t) := hcap u (u * t) hu (mul_pos hu ht')

end PachSelection
