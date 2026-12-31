module

public import SharedRate

@[expose] public section
noncomputable section
namespace Multi.OracleReplay
open Filter Asymptotics Multi.LadderRounding

private theorem small_factor {η c : ℝ} (he : 0 < η) (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 60000000*δ^2/c ≤ η/4 := by
  let δ := min 1 (η*c/240000000)
  have pos : 0 < δ := by unfold δ; positivity
  have le : δ ≤ 1 := min_le_left _ _
  have bound : δ ≤ η*c/240000000 := min_le_right _ _
  refine ⟨δ,pos,le,?_⟩
  rw [div_le_iff₀ hc]
  nlinarith [mul_le_mul_of_nonneg_left le pos.le]

theorem eventual_small {ι : Type*} {l : Filter ι} {n b p a span : ι → ℕ} {η c : ℝ}
    (hn : Tendsto n l atTop) (he : 0 < η) (hc : 0 < c)
    (linear : ∀ᶠ i in l, c*(n i:ℝ) ≤ b i) (positive : ∀ᶠ i in l, 1 ≤ p i)
    (probes : (fun i => (p i:ℝ)) =o[l] (fun i => probeLimit (n i)))
    (gates : (fun i => (a i:ℝ)) =o[l] (fun i => priceLimit (n i) (b i) (p i)))
    (spread : (fun i => (span i:ℝ)) =o[l] (fun i => priceLimit (n i) (b i) (p i))) :
    ∀ᶠ i in l, (1 ≤ p i ∧ (p i:ℝ) ≤ (n i:ℝ)^(1-(3:ℝ)/4)) ∧
      a i + p i * charge (n i) + span i ≤ cutoff η (b i) (p i) (n i) + 1 := by
  obtain ⟨δ,hδ,le,small⟩ := small_factor he hc
  have pos : 0 < η/4 := by positivity
  filter_upwards [hn.eventually (eventually_ge_atTop 1100),linear,positive,probes.bound hδ,
    gates.bound pos,spread.bound pos] with i big hi hp pq ag sg
  have lp := log_one (show 2 ≤ n i by omega)
  have lpos : 0 < Real.logb 2 (n i) := lt_of_lt_of_le zero_lt_one lp
  have np : (0:ℝ) < n i := by positivity
  have qpos : 0 ≤ probeLimit (n i) := by unfold probeLimit; positivity
  have bpos : 0 ≤ priceLimit (n i) (b i) (p i) := by unfold priceLimit; positivity
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg qpos] at pq
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg bpos] at ag sg
  refine ⟨⟨hp,?_⟩,?_⟩
  · refine pq.trans ((mul_le_of_le_one_left qpos le).trans ?_)
    rw [probeLimit,show (1:ℝ)-3/4 = 1/4 by norm_num]
    exact div_le_self (by positivity) (Real.one_le_rpow lp (by norm_num))
  · have cost := (probe_expense big hp hc hi pq).trans (mul_le_mul_of_nonneg_right small bpos)
    have sum : (a i:ℝ) + (p i:ℝ)*charge (n i) + span i ≤ η * priceLimit (n i) (b i) (p i) := by
      linarith [mul_nonneg he.le bpos]
    have bound := sum.trans_lt (Nat.lt_floor_add_one (η * priceLimit (n i) (b i) (p i)))
    unfold priceLimit at bound
    unfold cutoff
    exact_mod_cast bound.le

end Multi.OracleReplay
