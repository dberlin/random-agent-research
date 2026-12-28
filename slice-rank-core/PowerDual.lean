module

public import CoverEnergy
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section
noncomputable section
namespace SliceCore.PowerDual
open Classical Finset Filter Topology
open CoverEnergy (Covers marginal marginal_nonneg le_marginal sum_marginal_mul)

/-! Weighted power covers on a finite incidence system, allowing repeated edges and empty
index types. The same scalar inequality proves weak duality and controls variations of
the objective at a box maximum, without differentiating at zero. -/

def s (a : ℝ) := 1 + 1 / a

variable {a : ℝ}

theorem one_lt_s (ha : 1 ≤ a) : 1 < s a :=
  lt_add_of_pos_right _ (div_pos zero_lt_one (zero_lt_one.trans_le ha))

theorem s_pos (ha : 1 ≤ a) : 0 < s a := zero_lt_one.trans (one_lt_s ha)

private theorem scalar_cost (ha : 1 ≤ a) {c p : ℝ} (hc : 0 < c) (hp : 0 ≤ p) :
    c ^ (-1 / a) * (c * p ^ a) ^ s a = p * (c * p ^ a) := by
  have ha0 := zero_lt_one.trans_le ha
  rw [s, Real.rpow_add_of_nonneg (mul_nonneg hc.le (Real.rpow_nonneg hp _)) zero_le_one
    (div_pos zero_lt_one ha0).le, Real.rpow_one,
    Real.mul_rpow hc.le (Real.rpow_nonneg hp a), one_div,
    Real.rpow_rpow_inv hp ha0.ne', neg_div, one_div, Real.rpow_neg hc.le]
  have ht := Real.rpow_pos_of_pos hc a⁻¹
  field_simp

/-- The pointwise gap for the weighted Young inequality. -/
def residual (a c p w : ℝ) :=
  c ^ (-1 / a) * w ^ s a + (s a - 1) * (c * p ^ (a + 1)) - s a * (p * w)

private theorem power_succ (ha : 1 ≤ a) {p : ℝ} (hp : 0 ≤ p) :
    p ^ (a + 1) = p ^ a * p := by
  rw [Real.rpow_add_of_nonneg hp (zero_le_one.trans ha) zero_le_one, Real.rpow_one]

private theorem residual_self (ha : 1 ≤ a) {c p : ℝ} (hc : 0 < c) (hp : 0 ≤ p) :
    residual a c p (c * p ^ a) = 0 := by
  rw [residual, scalar_cost ha hc hp, power_succ ha hp]
  ring

private theorem residual_pos (ha : 1 ≤ a) {c p w : ℝ} (hc : 0 < c) (hp : 0 ≤ p)
    (hw : 0 ≤ w) (hne : w ≠ c * p ^ a) : 0 < residual a c p w := by
  have ha0 := zero_lt_one.trans_le ha
  rcases hp.eq_or_lt with h | h
  · subst p
    rw [Real.zero_rpow ha0.ne', mul_zero] at hne
    rw [residual, Real.zero_rpow (add_pos ha0 zero_lt_one).ne', mul_zero, mul_zero,
      add_zero, zero_mul, mul_zero, sub_zero]
    exact mul_pos (Real.rpow_pos_of_pos hc _) (Real.rpow_pos_of_pos (hw.lt_of_ne hne.symm) _)
  let z := c * p ^ a
  have hz : 0 < z := mul_pos hc (Real.rpow_pos_of_pos h _)
  have hb := one_add_mul_self_lt_rpow_one_add
    (show -1 ≤ w / z - 1 by linarith [div_nonneg hw hz.le])
    (sub_ne_zero.mpr (show w / z ≠ 1 from fun he => hne ((div_eq_one_iff_eq hz.ne').mp he)))
    (one_lt_s ha)
  rw [show 1 + (w / z - 1) = w / z by ring, Real.div_rpow hw hz.le,
    lt_div_iff₀ (Real.rpow_pos_of_pos hz _)] at hb
  have ht := mul_lt_mul_of_pos_left hb (Real.rpow_pos_of_pos hc (-1 / a))
  rw [← mul_assoc, mul_right_comm, show c ^ (-1 / a) * z ^ s a = p * z from
    scalar_cost ha hc hp] at ht
  have hid : p * z * (1 + s a * (w / z - 1)) = s a * (p * w) - (s a - 1) * (p * z) := by
    field_simp
    ring
  rw [hid] at ht
  rw [residual, power_succ ha hp, ← mul_assoc c, mul_comm (c * p ^ a) p]
  change 0 < c ^ (-1 / a) * w ^ s a + (s a - 1) * (p * z) - s a * (p * w)
  linarith only [ht]

theorem residual_nonneg (ha : 1 ≤ a) {c p w : ℝ} (hc : 0 < c) (hp : 0 ≤ p)
    (hw : 0 ≤ w) : 0 ≤ residual a c p w := by
  by_cases h : w = c * p ^ a
  · rw [h, residual_self ha hc hp]
  exact (residual_pos ha hc hp hw h).le

theorem residual_eq_zero_iff (ha : 1 ≤ a) {c p w : ℝ} (hc : 0 < c) (hp : 0 ≤ p)
    (hw : 0 ≤ w) : residual a c p w = 0 ↔ w = c * p ^ a := by
  exact ⟨fun he => Classical.byContradiction fun hn => (residual_pos ha hc hp hw hn).ne' he,
    fun he => he.symm ▸ residual_self ha hc hp⟩

variable {E V : Type*} [Fintype E] [Fintype V]

def weight (edge : E → Finset V) (a : ℝ) (c : V → ℝ) (μ : E → ℝ) (j : V) :=
  c j * marginal edge μ j ^ a

def energy (a : ℝ) (c p : V → ℝ) := ∑ j, c j * p j ^ (a + 1)

def cost (a : ℝ) (c w : V → ℝ) := ∑ j, c j ^ (-1 / a) * w j ^ s a

def objective (edge : E → Finset V) (a : ℝ) (c : V → ℝ) (μ : E → ℝ) :=
  s a * ∑ e, μ e - (s a - 1) * energy a c (marginal edge μ)

structure Optimal (edge : E → Finset V) (a : ℝ) (c : V → ℝ) (μ : E → ℝ) : Prop where
  nonneg : 0 ≤ μ
  cover : Covers edge (weight edge a c μ)
  tight : ∀ e, 0 < μ e → ∑ j ∈ edge e, weight edge a c μ j = 1

variable {edge : E → Finset V} {c w : V → ℝ} {μ ν : E → ℝ}

omit [Fintype V] in
theorem weight_nonneg (edge : E → Finset V) (a : ℝ) (hc : ∀ j, 0 < c j) (hμ : 0 ≤ μ) :
    0 ≤ weight edge a c μ := fun j =>
  mul_nonneg (hc j).le (Real.rpow_nonneg (marginal_nonneg edge hμ j) _)

theorem gap (edge : E → Finset V) (a : ℝ) (c : V → ℝ) (μ : E → ℝ) (w : V → ℝ) :
    cost a c w - objective edge a c μ = (∑ j, residual a (c j) (marginal edge μ j) (w j)) +
      s a * ∑ e, μ e * ((∑ j ∈ edge e, w j) - 1) := by
  simp only [residual, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_marginal_mul,
    mul_sub, mul_one, cost, objective, energy]
  ring

omit [Fintype V] in
private theorem slack_nonneg (hμ : 0 ≤ μ) (hw : ∀ e, 0 < μ e → 1 ≤ ∑ j ∈ edge e, w j)
    (e : E) (_ : e ∈ univ) : 0 ≤ μ e * ((∑ j ∈ edge e, w j) - 1) := by
  rcases (show 0 ≤ μ e from hμ e).eq_or_lt with he | he
  · rw [← he, zero_mul]
  exact mul_nonneg he.le (sub_nonneg.mpr (hw e he))

/-- Only positive-mass edges need to be covered. -/
theorem weak_duality_on (ha : 1 ≤ a) (hc : ∀ j, 0 < c j) (hμ : 0 ≤ μ) (hw : 0 ≤ w)
    (hcov : ∀ e, 0 < μ e → 1 ≤ ∑ j ∈ edge e, w j) : objective edge a c μ ≤ cost a c w := by
  rw [← sub_nonneg, gap]
  exact add_nonneg (sum_nonneg fun j _ => residual_nonneg ha (hc j)
    (marginal_nonneg edge hμ j) (hw j)) (mul_nonneg (s_pos ha).le (sum_nonneg (slack_nonneg hμ hcov)))

theorem weak_duality (ha : 1 ≤ a) (hc : ∀ j, 0 < c j) (hμ : 0 ≤ μ) (hw : Covers edge w) :
    objective edge a c μ ≤ cost a c w :=
  weak_duality_on ha hc hμ hw.1 fun e _ => hw.2 e

theorem equality_iff (ha : 1 ≤ a) (hc : ∀ j, 0 < c j) (hμ : 0 ≤ μ) (hw : Covers edge w) :
    cost a c w = objective edge a c μ ↔ w = weight edge a c μ ∧
      ∀ e, 0 < μ e → ∑ j ∈ edge e, w j = 1 := by
  rw [← sub_eq_zero, gap]
  have hr (j : V) (_ : j ∈ univ) := residual_nonneg ha (hc j) (marginal_nonneg edge hμ j) (hw.1 j)
  have hs := slack_nonneg (edge := edge) (w := w) hμ (fun e _ => hw.2 e)
  rw [add_eq_zero_iff_of_nonneg (sum_nonneg hr) (mul_nonneg (s_pos ha).le (sum_nonneg hs)),
    mul_eq_zero, or_iff_right (s_pos ha).ne', sum_eq_zero_iff_of_nonneg hr,
    sum_eq_zero_iff_of_nonneg hs]
  constructor
  · rintro ⟨hr', hs'⟩
    refine ⟨funext fun j => (residual_eq_zero_iff ha (hc j) (marginal_nonneg edge hμ j)
      (hw.1 j)).mp (hr' j (mem_univ j)), fun e he => ?_⟩
    exact sub_eq_zero.mp ((mul_eq_zero.mp (hs' e (mem_univ e))).resolve_left he.ne')
  rintro ⟨rfl, ht⟩
  refine ⟨fun j _ => residual_self ha (hc j) (marginal_nonneg edge hμ j), ?_⟩
  intro e _
  rcases (show 0 ≤ μ e from hμ e).eq_or_lt with he | he
  · rw [← he, zero_mul]
  rw [ht e he, sub_self, mul_zero]

namespace Optimal

theorem energy_eq_mass (h : Optimal edge a c μ) (ha : 1 ≤ a) :
    energy a c (marginal edge μ) = ∑ e, μ e := by
  calc
    _ = ∑ j, marginal edge μ j * weight edge a c μ j := by
      apply sum_congr rfl
      intro j _
      rw [weight, power_succ ha (marginal_nonneg edge h.nonneg j)]
      ring
    _ = _ := by
      rw [sum_marginal_mul]
      apply sum_congr rfl
      intro e _
      rcases (show 0 ≤ μ e from h.nonneg e).eq_or_lt with he | he
      · rw [← he, zero_mul]
      rw [h.tight e he, mul_one]

theorem objective_eq_mass (h : Optimal edge a c μ) (ha : 1 ≤ a) :
    objective edge a c μ = ∑ e, μ e := by
  rw [objective, h.energy_eq_mass ha]
  ring

theorem cost_eq_mass (h : Optimal edge a c μ) (ha : 1 ≤ a) (hc : ∀ j, 0 < c j) :
    cost a c (weight edge a c μ) = ∑ e, μ e :=
  ((equality_iff ha hc h.nonneg h.cover).mpr ⟨rfl, h.tight⟩).trans (h.objective_eq_mass ha)

theorem isMax (h : Optimal edge a c μ) (ha : 1 ≤ a) (hc : ∀ j, 0 < c j) (hν : 0 ≤ ν) :
    objective edge a c ν ≤ objective edge a c μ := by
  rw [h.objective_eq_mass ha, ← h.cost_eq_mass ha hc]
  exact weak_duality ha hc hν h.cover

theorem isMin (h : Optimal edge a c μ) (ha : 1 ≤ a) (hc : ∀ j, 0 < c j) (hw : Covers edge w) :
    cost a c (weight edge a c μ) ≤ cost a c w := by
  rw [h.cost_eq_mass ha hc, ← h.objective_eq_mass ha]
  exact weak_duality ha hc h.nonneg hw

theorem unique_cover (h : Optimal edge a c μ) (ha : 1 ≤ a) (hc : ∀ j, 0 < c j)
    (hw : Covers edge w) (heq : cost a c w = cost a c (weight edge a c μ)) :
    w = weight edge a c μ := by
  apply ((equality_iff ha hc h.nonneg hw).mp _).1
  rw [heq, h.cost_eq_mass ha hc, h.objective_eq_mass ha]

end Optimal

omit [Fintype V] in
private theorem continuous_marginal (edge : E → Finset V) (j : V) :
    Continuous (fun μ => marginal edge μ j) := by
  apply continuous_finsetSum
  intro e _
  by_cases hj : j ∈ edge e
  · simp only [hj, ↓reduceIte]; exact continuous_apply e
  · simp only [hj, ↓reduceIte]; exact continuous_const

private theorem continuous_objective (edge : E → Finset V) (ha : 1 ≤ a) (c : V → ℝ) :
    Continuous (objective edge a c) := by
  exact (continuous_const.mul (continuous_finsetSum univ fun e _ => continuous_apply e)).sub
    (continuous_const.mul (continuous_finsetSum univ fun j _ => continuous_const.mul
      ((continuous_marginal edge j).rpow_const (fun _ => Or.inr (by linarith : 0 ≤ a + 1)))))

/-- Evaluate both gaps against the weights at the *new* masses. This gives the
one-sided variation bound needed for the box maximum, even at zero marginals. -/
private theorem variation (ha : 1 ≤ a) (hc : ∀ j, 0 < c j) (hμ : 0 ≤ μ) (hν : 0 ≤ ν)
    (hm : objective edge a c ν ≤ objective edge a c μ) :
    0 ≤ ∑ e, (ν e - μ e) * ((∑ j ∈ edge e, weight edge a c ν j) - 1) := by
  let u := weight edge a c ν
  have h₁ := gap edge a c μ u
  have h₂ := gap edge a c ν u
  have hz : (∑ j, residual a (c j) (marginal edge ν j) (u j)) = 0 :=
    sum_eq_zero fun j _ => residual_self ha (hc j) (marginal_nonneg edge hν j)
  have hr : 0 ≤ ∑ j, residual a (c j) (marginal edge μ j) (u j) :=
    sum_nonneg fun j _ => residual_nonneg ha (hc j) (marginal_nonneg edge hμ j)
      (weight_nonneg edge a hc hν j)
  simp only [sub_mul, sum_sub_distrib]
  apply sub_nonneg.mpr
  apply le_of_mul_le_mul_left _ (s_pos ha)
  linarith only [hm, h₁, h₂, hz, hr]

/-- At the cap determined by one vertex of the edge, that vertex alone covers it. -/
theorem exists_optimal (edge : E → Finset V) (hne : ∀ e, (edge e).Nonempty)
    (ha : 1 ≤ a) (hc : ∀ j, 0 < c j) : ∃ μ, Optimal edge a c μ := by
  let x (e : E) := (hne e).choose
  have hx (e : E) : x e ∈ edge e := (hne e).choose_spec
  let cap (e : E) := (1 / c (x e)) ^ a⁻¹
  have hcap : 0 ≤ cap := fun e => Real.rpow_nonneg (div_pos zero_lt_one (hc (x e))).le _
  obtain ⟨μ, hμ, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Set.Icc 0 cap).Nonempty from ⟨0, le_rfl, hcap⟩)
    (continuous_objective edge ha c).continuousOn
  let q (e : E) (t : ℝ) := ∑ j ∈ edge e, weight edge a c (Function.update μ e t) j
  have hq (e : E) : q e (μ e) = ∑ j ∈ edge e, weight edge a c μ j := by simp [q]
  have hcont (e : E) : Continuous (q e) := by
    have hu : Continuous (fun t => Function.update μ e t) := by
      apply continuous_pi
      intro i
      by_cases hi : i = e
      · subst i; simp only [Function.update_self]; exact continuous_id
      simp only [Function.update_of_ne hi]; exact continuous_const
    exact continuous_finsetSum _ fun j _ => continuous_const.mul
      (((continuous_marginal edge j).comp hu).rpow_const fun _ => Or.inr (zero_le_one.trans ha))
  have step (e : E) (t : ℝ) (hl : 0 ≤ t) (hu : t ≤ cap e) :
      0 ≤ (t - μ e) * (q e t - 1) := by
    have hb : Function.update μ e t ∈ Set.Icc 0 cap := by
      constructor
      · intro i
        by_cases hi : i = e
        · subst i; simpa using hl
        rw [Function.update_of_ne hi]; exact hμ.1 i
      intro i
      by_cases hi : i = e
      · subst i; simpa using hu
      rw [Function.update_of_ne hi]; exact hμ.2 i
    have hv := variation ha hc hμ.1 hb.1 (hmax hb)
    rw [sum_eq_single_of_mem e (mem_univ e) (fun i _ hi => by
      rw [Function.update_of_ne hi, sub_self, zero_mul]), Function.update_self] at hv
    exact hv
  have hw := weight_nonneg edge a hc hμ.1
  have cover (e : E) : 1 ≤ ∑ j ∈ edge e, weight edge a c μ j := by
    rcases (hμ.2 e).eq_or_lt with he | he
    · have hp := le_marginal hμ.1 (hx e)
      rw [he] at hp
      have ht := Real.rpow_le_rpow (hcap e) hp (zero_le_one.trans ha)
      unfold cap at ht
      rw [Real.rpow_inv_rpow (div_pos zero_lt_one (hc (x e))).le (zero_lt_one.trans_le ha).ne'] at ht
      exact ((div_le_iff₀' (hc (x e))).mp ht).trans (single_le_sum (fun j _ => hw j) (hx e))
    rw [← hq]
    by_contra! h
    have H : ∀ᶠ t in 𝓝 (μ e), t < cap e ∧ q e t < 1 :=
      (eventually_lt_nhds he).and ((hcont e).continuousAt.tendsto.eventually (eventually_lt_nhds h))
    obtain ⟨t, ⟨hu, hlt⟩, ht⟩ := ((H.filter_mono nhdsWithin_le_nhds).and
      (show ∀ᶠ t in 𝓝[>] (μ e), μ e < t from self_mem_nhdsWithin)).exists
    exact (step e t ((hμ.1 e).trans ht.le) hu.le).not_gt
      (mul_neg_of_pos_of_neg (sub_pos.mpr ht) (sub_neg.mpr hlt))
  refine ⟨μ, hμ.1, ⟨hw, cover⟩, ?_⟩
  intro e hp
  apply le_antisymm _ (cover e)
  rw [← hq]
  by_contra! h
  have H : ∀ᶠ t in 𝓝 (μ e), 0 < t ∧ 1 < q e t :=
    (eventually_gt_nhds hp).and ((hcont e).continuousAt.tendsto.eventually (eventually_gt_nhds h))
  obtain ⟨t, ⟨hl, hgt⟩, ht⟩ := ((H.filter_mono nhdsWithin_le_nhds).and
    (show ∀ᶠ t in 𝓝[<] (μ e), t < μ e from self_mem_nhdsWithin)).exists
  exact (step e t hl.le (ht.le.trans (hμ.2 e))).not_gt
    (mul_neg_of_neg_of_pos (sub_neg.mpr ht) (sub_pos.mpr hgt))

theorem optimal_of_isMax (hne : ∀ e, (edge e).Nonempty) (ha : 1 ≤ a) (hc : ∀ j, 0 < c j)
    (hμ : 0 ≤ μ) (hm : ∀ ν, 0 ≤ ν → objective edge a c ν ≤ objective edge a c μ) :
    Optimal edge a c μ := by
  obtain ⟨ν, hν⟩ := exists_optimal edge hne ha hc
  have heq : cost a c (weight edge a c ν) = objective edge a c μ := by
    apply le_antisymm _ (weak_duality ha hc hμ hν.cover)
    rw [hν.cost_eq_mass ha hc, ← hν.objective_eq_mass ha]
    exact hm ν hν.nonneg
  obtain ⟨hw, ht⟩ := (equality_iff ha hc hμ hν.cover).mp heq
  exact ⟨hμ, hw ▸ hν.cover, hw ▸ ht⟩

/-- Recover the marginals for any supplied minimum, without choosing its basis here. -/
theorem exists_realizing (hne : ∀ e, (edge e).Nonempty) (ha : 1 ≤ a) (hc : ∀ j, 0 < c j)
    (hw : Covers edge w) (hm : ∀ u, Covers edge u → cost a c w ≤ cost a c u) :
    ∃ μ, Optimal edge a c μ ∧ w = weight edge a c μ ∧
      ∀ j, marginal edge μ j = (w j / c j) ^ (1 / a) := by
  obtain ⟨μ, h⟩ := exists_optimal edge hne ha hc
  have he := h.unique_cover ha hc hw (le_antisymm (hm _ h.cover) (h.isMin ha hc hw))
  refine ⟨μ, h, he, fun j => ?_⟩
  rw [he, weight, mul_div_cancel_left₀ _ (hc j).ne', one_div,
    Real.rpow_rpow_inv (marginal_nonneg edge h.nonneg j) (zero_lt_one.trans_le ha).ne']

/-- The list-vector choice of multiplier preserves the original inverse price. -/
theorem list_price (ha : 1 ≤ a) {α : ℝ} (hα : 0 < α) :
    (α ^ a) ^ (-1 / a) = α⁻¹ := by
  rw [neg_div, one_div, Real.rpow_neg (Real.rpow_nonneg hα.le _),
    Real.rpow_rpow_inv hα.le (zero_lt_one.trans_le ha).ne']

/-- Fixed-support power duality, including attainment, tightness, total mass and uniqueness. -/
theorem exists_duality (edge : E → Finset V) (hne : ∀ e, (edge e).Nonempty)
    (ha : 1 ≤ a) (hc : ∀ j, 0 < c j) :
    ∃ μ : E → ℝ, 0 ≤ μ ∧ Covers edge (weight edge a c μ) ∧
      (∀ e, 0 < μ e → ∑ j ∈ edge e, weight edge a c μ j = 1) ∧
      objective edge a c μ = ∑ e, μ e ∧ cost a c (weight edge a c μ) = ∑ e, μ e ∧
      (∀ ν, 0 ≤ ν → objective edge a c ν ≤ objective edge a c μ) ∧
      (∀ w, Covers edge w → cost a c (weight edge a c μ) ≤ cost a c w) ∧
      ∀ w, Covers edge w → cost a c w = cost a c (weight edge a c μ) → w = weight edge a c μ := by
  obtain ⟨μ, h⟩ := exists_optimal edge hne ha hc
  exact ⟨μ, h.nonneg, h.cover, h.tight, h.objective_eq_mass ha, h.cost_eq_mass ha hc,
    fun _ => h.isMax ha hc, fun _ => h.isMin ha hc, fun _ => h.unique_cover ha hc⟩

theorem empty_optimal [IsEmpty E] (edge : E → Finset V) (ha : 1 ≤ a) (hc : ∀ j, 0 < c j) :
    Optimal edge a c 0 ∧ objective edge a c 0 = 0 ∧ cost a c (weight edge a c 0) = 0 := by
  have h : Optimal edge a c 0 := ⟨le_rfl, ⟨weight_nonneg edge a hc le_rfl, fun e => isEmptyElim e⟩,
    fun e => isEmptyElim e⟩
  exact ⟨h, by rw [h.objective_eq_mass ha]; simp, by rw [h.cost_eq_mass ha hc]; simp⟩

#print axioms residual_eq_zero_iff
#print axioms weak_duality_on
#print axioms equality_iff
#print axioms Optimal.energy_eq_mass
#print axioms Optimal.unique_cover
#print axioms exists_optimal
#print axioms optimal_of_isMax
#print axioms exists_realizing
#print axioms list_price
#print axioms exists_duality
#print axioms empty_optimal

end SliceCore.PowerDual
